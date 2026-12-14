/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Order.Fin.Basic
public import CSLibExt.MachineLearning.Attention.Basic

/-!
# Unique-hard and soft-attention transformer language recognizers

Three families of fixed-depth transformer encoders used as recognizers of formal languages. The
families come from different sources and are not interchangeable.

* **Hahn's models** (`HahnTransformer`): the layer-0 activation at position `i` combines the
  embedding of the `i`-th symbol with a positional embedding `p_i` that does not depend on the
  input. In each layer, each head at position `i` attends over the full row, by hard attention
  (the value at the first score maximizer) or soft attention (the softmax-weighted average).
  Acceptance is read at the end-of-sequence position.
* **Hao, Angluin and Frank's models**: the generalized transformer (`GeneralizedTransformer`),
  its unique-hard-attention pooling (`uniqueHardPool`, the leftmost score maximizer), the class
  GUHAT (`GeneralizedTransformer.IsGUHAT`), the restricted transformers over `ℚ^d`
  (`GeneralizedTransformer.IsRestricted`) and the class UHAT (`GeneralizedTransformer.IsUHAT`).
* **Masked hard-attention transformers** (`MaskedHardAttentionTransformer`): each layer has one
  attention head with no mask, a strict future mask or a strict past mask, and leftmost or
  rightmost tie-breaking. Each layer adds residual connections and a two-layer ReLU network.
  Acceptance uses a linear readout at the last position.

## Conventions

* Strings are lists over the alphabet `α`, written $\Sigma$ in the sources. An end-of-sequence
  symbol, written `$` by Hao, Angluin and Frank, is `none : Option α`. A word `w` is presented to
  Hahn's and to Hao, Angluin and Frank's models as `w$` (`endMarked`), of length `|w| + 1`.
* Positions are elements of `Fin n`. Positional embeddings and input functions receive the
  one-based position `i + 1`, as in the sources.
* A feedforward ReLU network (`ReLUNet`) is a composite of affine maps with the coordinatewise
  `max · 0` between consecutive ones.

## References

* M. Hahn, "Theoretical limitations of self-attention in neural sequence models", *Trans. Assoc.
  Comput. Linguist.* 8 (2020), 156–171, §3, Eqs. (1)–(3), footnote 1 and "Formalizing Language
  Recognition", read in arXiv:1906.06755v2.
* Y. Hao, D. Angluin and R. Frank, "Formal language recognition by hard attention transformers:
  perspectives from circuit complexity", *Trans. Assoc. Comput. Linguist.* 10 (2022), 800–810,
  §4, Definitions 7–12, in the numbering of arXiv:2204.06618v1.
* A. Yang, D. Chiang and D. Angluin, "Masked hard-attention transformers recognize exactly the
  star-free languages", *Advances in Neural Information Processing Systems* 37 (NeurIPS 2024),
  §4.1, read in arXiv:2310.13897v4.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.TransformerRecognizer

open Matrix

/-! ### Shared pieces -/

open Classical in
/-- **Best-scoring positions.** For a set $U$ of positions and scores $a_j$, the positions of $U$
with maximal score, $\{j \in U \mid \forall j' \in U,\ a_{j'} \le a_j\}$.

Source: A. Yang, D. Chiang and D. Angluin, "Masked hard-attention transformers recognize exactly
the star-free languages", NeurIPS 2024, §4.1 (the set $B_i$). -/
noncomputable def bestPositions {n : ℕ} (U : Finset (Fin n)) (a : Fin n → ℝ) : Finset (Fin n) :=
  U.filter fun j => ∀ j' ∈ U, a j' ≤ a j

/-- A nonempty set of positions has a best-scoring position. -/
theorem bestPositions_nonempty {n : ℕ} {U : Finset (Fin n)} (hU : U.Nonempty) (a : Fin n → ℝ) :
    (bestPositions U a).Nonempty := by
  classical
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image U a hU
  refine ⟨j, ?_⟩
  unfold bestPositions
  rw [Finset.mem_filter]
  exact ⟨hj, hmax⟩

/-- **Tie-breaking rule** of unique hard attention: choose the leftmost or the rightmost of the
best-scoring positions. -/
inductive TieBreak
  | leftmost
  | rightmost

/-- **Tie-breaking.** The least (`leftmost`) or the greatest (`rightmost`) element of a nonempty
set of positions.

Source: A. Yang, D. Chiang and D. Angluin, "Masked hard-attention transformers recognize exactly
the star-free languages", NeurIPS 2024, §4.1 (the tie-breaking function $C$). -/
noncomputable def TieBreak.select {n : ℕ} : TieBreak → (s : Finset (Fin n)) → s.Nonempty → Fin n
  | .leftmost, s, h => s.min' h
  | .rightmost, s, h => s.max' h

/-- **Feedforward ReLU network.** A network from `𝕜^m` to `𝕜^k` is either an affine map
`x ↦ W x + b`, or an affine map `𝕜^m → 𝕜^l` followed by the coordinatewise ReLU `max · 0` and a
network from `𝕜^l` to `𝕜^k`. -/
inductive ReLUNet (𝕜 : Type*) : ℕ → ℕ → Type _
  | affine {m k : ℕ} (W : Matrix (Fin k) (Fin m) 𝕜) (b : Fin k → 𝕜) : ReLUNet 𝕜 m k
  | layer {m l k : ℕ} (W : Matrix (Fin l) (Fin m) 𝕜) (b : Fin l → 𝕜) (rest : ReLUNet 𝕜 l k) :
      ReLUNet 𝕜 m k

/-- **Evaluation of a feedforward ReLU network.** An affine network maps `x` to `W x + b`; a
network that starts with a hidden layer maps `x` to the rest of the network evaluated at
`max (W x + b) 0`, the ReLU taken coordinatewise. -/
def ReLUNet.eval {𝕜 : Type*} [Semiring 𝕜] [LinearOrder 𝕜] :
    {m k : ℕ} → ReLUNet 𝕜 m k → (Fin m → 𝕜) → Fin k → 𝕜
  | _, _, .affine W b, x => W *ᵥ x + b
  | _, _, .layer W b rest, x => rest.eval fun t => max ((W *ᵥ x + b) t) 0

/-- **End-marked input.** For a word $w = w_1 \cdots w_n$ over $\alpha$, the string
$w_1 \cdots w_n \$$ of length $n + 1$, with the end-of-sequence symbol $\$$ as `none`. -/
def endMarked {α : Type*} (w : List α) : Fin (w.length + 1) → Option α :=
  fun i => w[i.val]?

/-! ### Hahn's hard- and soft-attention transformers -/

/-- **Hahn's attention modes.** Hard attention takes the value at the first score maximizer,
and soft attention the softmax-weighted average of the values. -/
inductive HahnAttention
  | hard
  | soft

/-- **Attention weights of Hahn's models.** For scores $a_1, \dots, a_n$ over the full row, hard
attention puts weight $1$ on the first position maximizing $a_j$ and $0$ elsewhere, and soft
attention uses $\operatorname{softmax}(a)$.

Source: M. Hahn, "Theoretical limitations of self-attention in neural sequence models", TACL 8
(2020), §3, the weights $\hat a^{(k,h)}_{i,j}$ and footnote 1 (ties go to the first maximizer),
read in arXiv:1906.06755v2. -/
noncomputable def HahnAttention.weights {n : ℕ} :
    HahnAttention → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ
  | .hard, a => fun j =>
      if j = TieBreak.leftmost.select (bestPositions Finset.univ a)
        (bestPositions_nonempty Finset.univ_nonempty a) then 1 else 0
  | .soft, a => softmax a

/-- **Hahn's transformer.** A transformer with $L$ layers, $H$ heads per layer, embedding
dimension $k$ and activation dimension $m$ over the alphabet $\alpha$ with an end-of-sequence
symbol consists of an input embedding $v$ of the symbols, positional embeddings
$p_1, p_2, \ldots$ independent of the input, a map $f$ combining them into the layer-0
activations $y^{(0)}_i = f(v_{x_i}, p_i)$ (for example addition or concatenation), attention score
functions $f^{\mathrm{att}}_{k,h}$, a map $f^{\mathrm{act}}$ computing $y^{(k)}_i$ from
$y^{(k-1)}_i$ and the head outputs, and a readout of acceptance from the last activation.

Source: M. Hahn, "Theoretical limitations of self-attention in neural sequence models", TACL 8
(2020), §3, Eqs. (1)–(3), read in arXiv:1906.06755v2. The source implements $f^{\mathrm{act}}$
by a feedforward network with a skip connection; its hard-attention results assume nothing about
these maps, and they are arbitrary here. As in Eq. (3), one map $f^{\mathrm{act}}$ serves every
layer. -/
structure HahnTransformer (α : Type*) (k m L H : ℕ) where
  /-- The input embedding $v$ of the symbols, with `none` the end-of-sequence symbol. -/
  embed : Option α → Fin k → ℝ
  /-- The positional embeddings $p_1, p_2, \ldots$, indexed from `1`. -/
  pos : ℕ → Fin k → ℝ
  /-- The map $f$ combining an input embedding and a positional embedding. -/
  combine : (Fin k → ℝ) → (Fin k → ℝ) → Fin m → ℝ
  /-- The attention score functions $f^{\mathrm{att}}_{k,h}$. -/
  score : Fin L → Fin H → (Fin m → ℝ) → (Fin m → ℝ) → ℝ
  /-- The map $f^{\mathrm{act}}$ of the previous activation and the head outputs. -/
  act : (Fin m → ℝ) → (Fin H → Fin m → ℝ) → Fin m → ℝ
  /-- The readout of acceptance from the last activation. -/
  out : (Fin m → ℝ) → Bool

namespace HahnTransformer

variable {α : Type*} {k m L H : ℕ}

/-- **Activations of Hahn's transformer.** On an input $x_1 \cdots x_{n+1}$, the layer-0
activation at position $i$ is $f(v_{x_i}, p_i)$. For layer $l + 1 \le L$, head $h$ at position
$i$ outputs $b_{i,h} = \sum_j \hat a_{i,j} y^{(l)}_j$ with the weights of the attention mode for the
scores $a_{i,j} = f^{\mathrm{att}}_{l,h}(y^{(l)}_i, y^{(l)}_j)$ over the full row, and
$y^{(l+1)}_i = f^{\mathrm{act}}(y^{(l)}_i, b_{i,1}, \dots, b_{i,H})$. Layers past $L$ change
nothing.

Source: M. Hahn, "Theoretical limitations of self-attention in neural sequence models", TACL 8
(2020), §3, Eqs. (1)–(3), read in arXiv:1906.06755v2. -/
noncomputable def activations (T : HahnTransformer α k m L H) (mode : HahnAttention) {n : ℕ}
    (x : Fin (n + 1) → Option α) : ℕ → Fin (n + 1) → Fin m → ℝ
  | 0, i => T.combine (T.embed (x i)) (T.pos (i.val + 1))
  | l + 1, i =>
    if hl : l < L then
      T.act (T.activations mode x l i) fun h =>
        ∑ j, mode.weights (fun j' => T.score ⟨l, hl⟩ h (T.activations mode x l i)
          (T.activations mode x l j')) j • T.activations mode x l j
    else T.activations mode x l i

/-- **Acceptance by Hahn's transformer.** With the attention mode `mode`, the transformer accepts
a word $w$ if its readout of the last-layer activation at the end-of-sequence position of
$w\$$ is `true`.

Source: M. Hahn, "Theoretical limitations of self-attention in neural sequence models", TACL 8
(2020), §3, "Formalizing Language Recognition" (the label is computed from the last activation
$y^{(L)}_n$, obtained after reading the end-of-sequence symbol), read in arXiv:1906.06755v2. -/
def Accepts (T : HahnTransformer α k m L H) (mode : HahnAttention) (w : List α) : Prop :=
  T.out (T.activations mode (endMarked w) L (Fin.last w.length)) = true

/-- **Language of Hahn's transformer.** The words the transformer accepts with the attention
mode `mode`. -/
def language (T : HahnTransformer α k m L H) (mode : HahnAttention) : Set (List α) :=
  {w | T.Accepts mode w}

end HahnTransformer

/-! ### Hao, Angluin and Frank's generalized and unique-hard-attention transformers -/

/-- **Generalized transformer** (Hao, Angluin and Frank, Definition 7). A generalized transformer
with $K$ layers and $H$ attention heads over the alphabet $\alpha$ and the set $A$ of activation
values consists of an input function
$f : (\alpha \cup \{\$\}) \times \mathbb{N} \times \mathbb{N} \to A$, attention functions
$f^{\mathrm{att}}_{k,h} : A \times A \to \mathbb{R}$, a pooling function, activation functions
$f^{\mathrm{act}}_k : A^{H+1} \to A$ and a model output function $g : A \to \{0, 1\}$.

The pooling function here also receives the position $i$ whose row it pools. Definition 7's
pooling functions $A^* \times \mathbb{R}^* \to A$ are those that ignore it; the masked versions of
Definition 12 use it.

Source: Y. Hao, D. Angluin and R. Frank, "Formal language recognition by hard attention
transformers: perspectives from circuit complexity", TACL 10 (2022), §4.1, Definition 7, in the
numbering of arXiv:2204.06618v1. -/
structure GeneralizedTransformer (α : Type*) (A : Type*) (K H : ℕ) where
  /-- The input function $f(\sigma, i, n)$, with `none` the end-of-sequence symbol $\$$. -/
  input : Option α → ℕ → ℕ → A
  /-- The attention functions $f^{\mathrm{att}}_{k,h}$. -/
  score : Fin K → Fin H → A → A → ℝ
  /-- The pooling function, of the length `n + 1`, the position, the activations and the scores. -/
  pool : (n : ℕ) → Fin (n + 1) → (Fin (n + 1) → A) → (Fin (n + 1) → ℝ) → A
  /-- The activation functions $f^{\mathrm{act}}_k$. -/
  act : Fin K → A → (Fin H → A) → A
  /-- The model output function $g$. -/
  out : A → Bool

/-- **Unique hard attention function** (Hao, Angluin and Frank, Definition 8). On activations
$y_1, \dots, y_n$ and scores $a_1, \dots, a_n$, the value $y_j$ at the least position $j$
maximizing $a_j$.

Source: Y. Hao, D. Angluin and R. Frank, "Formal language recognition by hard attention
transformers: perspectives from circuit complexity", TACL 10 (2022), §4.2, Definition 8, in the
numbering of arXiv:2204.06618v1. -/
noncomputable def uniqueHardPool {A : Type*} {n : ℕ} (y : Fin (n + 1) → A)
    (a : Fin (n + 1) → ℝ) : A :=
  y (TieBreak.leftmost.select (bestPositions Finset.univ a)
    (bestPositions_nonempty Finset.univ_nonempty a))

/-- **Masking of unique hard attention.** No masking, future masking (position $i$ sees the
positions $j \le i$) or past masking (position $i$ sees the positions $j \ge i$). -/
inductive PoolMask
  | none
  | future
  | past

/-- **Positions visible under a mask.** All positions without masking, the positions $j \le i$
under future masking and the positions $j \ge i$ under past masking.

Source: Y. Hao, D. Angluin and R. Frank, "Formal language recognition by hard attention
transformers: perspectives from circuit complexity", TACL 10 (2022), §4.3, in the numbering of
arXiv:2204.06618v1. -/
def PoolMask.visible {n : ℕ} : PoolMask → Fin n → Finset (Fin n)
  | .none, _ => Finset.univ
  | .future, i => Finset.univ.filter (· ≤ i)
  | .past, i => Finset.univ.filter (i ≤ ·)

/-- Every position is visible to itself. -/
theorem PoolMask.mem_visible_self {n : ℕ} (μ : PoolMask) (i : Fin n) : i ∈ μ.visible i := by
  cases μ <;> simp [PoolMask.visible]

/-- **Masked unique hard attention function.** At position $i$, the value $y_j$ at the least
position $j$ maximizing $a_j$ among the positions visible from $i$; without masking this is the
unique hard attention function.

Source: Y. Hao, D. Angluin and R. Frank, "Formal language recognition by hard attention
transformers: perspectives from circuit complexity", TACL 10 (2022), §4.3 and Definition 12, in
the numbering of arXiv:2204.06618v1. -/
noncomputable def maskedUniqueHardPool {A : Type*} (μ : PoolMask) (n : ℕ) (i : Fin (n + 1))
    (y : Fin (n + 1) → A) (a : Fin (n + 1) → ℝ) : A :=
  y (TieBreak.leftmost.select (bestPositions (μ.visible i) a)
    (bestPositions_nonempty ⟨i, μ.mem_visible_self i⟩ a))

namespace GeneralizedTransformer

variable {α A : Type*} {K H : ℕ}

/-- **Activation values of a generalized transformer.** On an input $x_1 \cdots x_{n+1}$, the
initial activation at position $i$ is $f(x_i, i, n + 1)$. For layer $l + 1 \le K$, head $h$ at
position $i$ outputs the pooling of the previous activations with the scores
$a_{i,j} = f^{\mathrm{att}}_{l,h}(y^{(l)}_i, y^{(l)}_j)$, and
$y^{(l+1)}_i = f^{\mathrm{act}}_l(y^{(l)}_i, b_{i,1}, \dots, b_{i,H})$. Layers past $K$ change
nothing.

Source: Y. Hao, D. Angluin and R. Frank, "Formal language recognition by hard attention
transformers: perspectives from circuit complexity", TACL 10 (2022), §4.1, Definition 7, in the
numbering of arXiv:2204.06618v1. -/
def activations (T : GeneralizedTransformer α A K H) {n : ℕ} (x : Fin (n + 1) → Option α) :
    ℕ → Fin (n + 1) → A
  | 0, i => T.input (x i) (i.val + 1) (n + 1)
  | l + 1, i =>
    if hl : l < K then
      T.act ⟨l, hl⟩ (T.activations x l i) fun h =>
        T.pool n i (T.activations x l) fun j =>
          T.score ⟨l, hl⟩ h (T.activations x l i) (T.activations x l j)
    else T.activations x l i

/-- **Acceptance by a generalized transformer.** The transformer accepts a word $x$ if the model
output function applied to the last activation value of $x\$$ is $1$.

Source: Y. Hao, D. Angluin and R. Frank, "Formal language recognition by hard attention
transformers: perspectives from circuit complexity", TACL 10 (2022), §4.1, Definition 7 ("The
language recognized by $T$ … is the set of strings $x \in \alpha^*$ such that $T$ accepts
$x\$$"), in the numbering of arXiv:2204.06618v1. -/
def Accepts (T : GeneralizedTransformer α A K H) (w : List α) : Prop :=
  T.out (T.activations (endMarked w) K (Fin.last w.length)) = true

/-- **Language recognized by a generalized transformer.** The words it accepts. -/
def language (T : GeneralizedTransformer α A K H) : Set (List α) :=
  {w | T.Accepts w}

/-- **Generalized unique hard attention transformer (GUHAT)** (Hao, Angluin and Frank,
Definition 10). A generalized transformer whose pooling function is the unique hard attention
function over the full row.

Source: Y. Hao, D. Angluin and R. Frank, "Formal language recognition by hard attention
transformers: perspectives from circuit complexity", TACL 10 (2022), §4.2, Definition 10, in the
numbering of arXiv:2204.06618v1. -/
def IsGUHAT (T : GeneralizedTransformer α A K H) : Prop :=
  ∀ n i y a, T.pool n i y a = uniqueHardPool y a

/-- **Restricted transformer of dimension $d$** (Hao, Angluin and Frank, Definition 11). A
generalized transformer with activation values in $\mathbb{Q}^d$ such that
- the input function is $f(\sigma, i, n) = f_e(\sigma) + p(i, n)$ for a token embedding
  $f_e : \alpha \cup \{\$\} \to \mathbb{Q}^d$ and a position embedding
  $p : \mathbb{N} \times \mathbb{N} \to \mathbb{Q}^d$;
- each attention function is $f^{\mathrm{att}}_{k,h}(y, y') = y^\top A_{k,h} y'$ for a matrix
  $A_{k,h} \in \mathbb{Q}^{d \times d}$;
- each activation function, on $y$ and the head outputs $b_1, \dots, b_H$, is computed by a
  feedforward ReLU network on their concatenation in $\mathbb{Q}^{(H+1)d}$;
- the model output function is $g(y) = 1$ exactly when the softmax of the output of a
  feedforward ReLU network $\mathbb{Q}^d \to \mathbb{Q}^2$ at $y$ gives probability at least $1/2$
  to the label $1$.

The source states the last condition as a feedforward ReLU network followed by a softmax layer,
with $g(y) = 1$ "if and only if the output of the network on input $y$ is greater than or equal to
$1/2$"; the two outputs of the network are read here as the scores of the labels $0$ and $1$. The
pooling functions allowed are those of Definition 12 (`IsUHAT`).

Source: Y. Hao, D. Angluin and R. Frank, "Formal language recognition by hard attention
transformers: perspectives from circuit complexity", TACL 10 (2022), §4.3, Definition 11, in the
numbering of arXiv:2204.06618v1. -/
def IsRestricted {d : ℕ} (T : GeneralizedTransformer α (Fin d → ℚ) K H) : Prop :=
  (∃ (fe : Option α → Fin d → ℚ) (p : ℕ → ℕ → Fin d → ℚ),
      ∀ σ i n, T.input σ i n = fe σ + p i n) ∧
    (∀ k h, ∃ M : Matrix (Fin d) (Fin d) ℚ,
      ∀ y y', T.score k h y y' = ((y ⬝ᵥ (M *ᵥ y') : ℚ) : ℝ)) ∧
    (∀ k, ∃ net : ReLUNet ℚ ((H + 1) * d) d, ∀ y b, T.act k y b =
      net.eval fun t => (Fin.cons y b : Fin (H + 1) → Fin d → ℚ)
        (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) ∧
    ∃ net : ReLUNet ℚ d 2, ∀ y,
      T.out y = decide ((1 : ℝ) / 2 ≤ softmax (fun c => ((net.eval y c : ℚ) : ℝ)) 1)

/-- **Unique hard attention transformer (UHAT)** (Hao, Angluin and Frank, Definition 12). A
restricted transformer of dimension $d$ whose pooling function is the unique hard attention
function or its future- or past-masked version.

Source: Y. Hao, D. Angluin and R. Frank, "Formal language recognition by hard attention
transformers: perspectives from circuit complexity", TACL 10 (2022), §4.3, Definition 12, in the
numbering of arXiv:2204.06618v1. -/
def IsUHAT {d : ℕ} (T : GeneralizedTransformer α (Fin d → ℚ) K H) : Prop :=
  T.IsRestricted ∧ ∃ μ : PoolMask, ∀ n i y a, T.pool n i y a = maskedUniqueHardPool μ n i y a

end GeneralizedTransformer

/-! ### Masked hard-attention transformers -/

/-- **Strict attention mask.** No masking, strict future masking (position $i$ sees the
positions $j < i$) or strict past masking (position $i$ sees the positions $j > i$). -/
inductive StrictMask
  | none
  | future
  | past

/-- **Unmasked positions.** All positions without masking, the positions $j < i$ under strict
future masking and the positions $j > i$ under strict past masking.

Source: A. Yang, D. Chiang and D. Angluin, "Masked hard-attention transformers recognize exactly
the star-free languages", NeurIPS 2024, §4.1 (the masks $M(i, j)$ and the set $U_i$). -/
def StrictMask.visible {n : ℕ} : StrictMask → Fin n → Finset (Fin n)
  | .none, _ => Finset.univ
  | .future, i => Finset.univ.filter (· < i)
  | .past, i => Finset.univ.filter (i < ·)

/-- **Masked hard-attention transformer layer** of width $d$. It consists of a bilinear score
function $f_S(x, x') = x^\top S x'$, a strict mask, a tie-breaking rule, a linear value function
$f_V(x) = V x$, and a two-layer feedforward network $x \mapsto W_2 \max(W_1 x + b_1, 0) + b_2$
with ReLU activations in between.

Source: A. Yang, D. Chiang and D. Angluin, "Masked hard-attention transformers recognize exactly
the star-free languages", NeurIPS 2024, §4.1, read in arXiv:2310.13897v4. -/
structure MaskedHardAttentionLayer (d : ℕ) where
  /-- The matrix $S$ of the bilinear score function. -/
  score : Matrix (Fin d) (Fin d) ℝ
  /-- The mask. -/
  mask : StrictMask
  /-- The tie-breaking rule. -/
  tie : TieBreak
  /-- The matrix $V$ of the linear value function. -/
  value : Matrix (Fin d) (Fin d) ℝ
  /-- The hidden width of the feedforward network. -/
  hidden : ℕ
  /-- The first weight matrix $W_1$ of the feedforward network. -/
  W₁ : Matrix (Fin hidden) (Fin d) ℝ
  /-- The first bias $b_1$. -/
  b₁ : Fin hidden → ℝ
  /-- The second weight matrix $W_2$. -/
  W₂ : Matrix (Fin d) (Fin hidden) ℝ
  /-- The second bias $b_2$. -/
  b₂ : Fin d → ℝ

namespace MaskedHardAttentionLayer

variable {d : ℕ}

/-- **Masked hard attention.** At position $i$, with $U_i$ the unmasked positions and $B_i$ the
positions of $U_i$ maximizing $f_S(x_i, x_j)$, the output is $f_V(x_{C(B_i)})$ for the
tie-breaking rule $C$ if $U_i \ne \emptyset$, and $0$ if $U_i = \emptyset$.

Source: A. Yang, D. Chiang and D. Angluin, "Masked hard-attention transformers recognize exactly
the star-free languages", NeurIPS 2024, §4.1, read in arXiv:2310.13897v4. -/
noncomputable def attention (layer : MaskedHardAttentionLayer d) {n : ℕ} (x : Fin n → Fin d → ℝ)
    (i : Fin n) : Fin d → ℝ :=
  if hU : (layer.mask.visible i).Nonempty then
    layer.value *ᵥ x (layer.tie.select
      (bestPositions (layer.mask.visible i) fun j => x i ⬝ᵥ (layer.score *ᵥ x j))
      (bestPositions_nonempty hU _))
  else 0

/-- **Masked hard-attention transformer layer.** The length-preserving map
$(x_1, \dots, x_n) \mapsto (y_1, \dots, y_n)$ with $c_i = \mathrm{att}(x)_i + x_i$ and
$y_i = \mathrm{ffn}(c_i) + c_i$.

Source: A. Yang, D. Chiang and D. Angluin, "Masked hard-attention transformers recognize exactly
the star-free languages", NeurIPS 2024, §4.1, Eq. (1), read in arXiv:2310.13897v4. -/
noncomputable def apply (layer : MaskedHardAttentionLayer d) {n : ℕ} (x : Fin n → Fin d → ℝ) :
    Fin n → Fin d → ℝ := fun i =>
  let c := layer.attention x i + x i
  (layer.W₂ *ᵥ (fun t => max ((layer.W₁ *ᵥ c + layer.b₁) t) 0) + layer.b₂) + c

end MaskedHardAttentionLayer

/-- **Masked hard-attention transformer with an output layer.** Over the alphabet $\alpha$ and of
width $d$, it consists of a word embedding $\alpha \to \mathbb{R}^d$, applied position by
position, a list of masked hard-attention transformer layers, applied in order, and the linear
output projection $x \mapsto w \cdot x$ of the last activation to a scalar.

Source: A. Yang, D. Chiang and D. Angluin, "Masked hard-attention transformers recognize exactly
the star-free languages", NeurIPS 2024, §4.1, read in arXiv:2310.13897v4. -/
structure MaskedHardAttentionTransformer (α : Type*) (d : ℕ) where
  /-- The word embedding. -/
  emb : α → Fin d → ℝ
  /-- The layers, in the order they are applied. -/
  layers : List (MaskedHardAttentionLayer d)
  /-- The vector $w$ of the linear output projection. -/
  readout : Fin d → ℝ

namespace MaskedHardAttentionTransformer

variable {α : Type*} {d : ℕ}

/-- **Final activations.** On a word $w$, the activations after the word embedding and all the
layers, at the positions of $w$.

Source: A. Yang, D. Chiang and D. Angluin, "Masked hard-attention transformers recognize exactly
the star-free languages", NeurIPS 2024, §4.1 ($T = \mathrm{layer}_k \circ \dots \circ
\mathrm{layer}_1 \circ \mathrm{emb}$), read in arXiv:2310.13897v4. -/
noncomputable def output (T : MaskedHardAttentionTransformer α d) (w : List α) :
    Fin w.length → Fin d → ℝ :=
  T.layers.foldl (fun x layer => layer.apply x) fun i => T.emb w[i]

/-- **Acceptance by a masked hard-attention transformer.** The transformer accepts a nonempty
word $w$ if the linear output projection of the final activation at the last position of $w$ is
nonnegative; the empty word is not accepted.

Source: A. Yang, D. Chiang and D. Angluin, "Masked hard-attention transformers recognize exactly
the star-free languages", NeurIPS 2024, §2 (strings are nonempty) and §4.1 (the output layer),
read in arXiv:2310.13897v4. -/
def Accepts (T : MaskedHardAttentionTransformer α d) (w : List α) : Prop :=
  ∃ h : 0 < w.length, 0 ≤ T.readout ⬝ᵥ T.output w ⟨w.length - 1, by omega⟩

/-- **Language recognized by a masked hard-attention transformer.** The words it accepts. -/
def language (T : MaskedHardAttentionTransformer α d) : Set (List α) :=
  {w | T.Accepts w}

end MaskedHardAttentionTransformer

end Cslib.MachineLearning.TransformerRecognizer
