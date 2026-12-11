/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ZigZagExpanderFamily

/-!
# Oracle evaluations of recursive zig-zag rotations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.3, Constructions 4.36 and 4.38 and Proposition 4.37, pp. 113–114: Vadhan gives two graph
recurrences and discusses their running times. Here rotations of supplied bases are evaluated
with exact oracle-call counts; only the ordinary family's spectral parameters are asserted. -/

public section

namespace MathlibExt.Combinatorics.RotationMap

variable {V K L J : Type*}

private abbrev Charged (V L : Type*) := (V × L) → ℕ × (V × L)
private abbrev Agrees (f : Charged V L) (G : RotationMap V L) (n : ℕ) :=
  ∀ p, f p = (n, G.rot p)

-- Charge at oracle invocations, not for tuple operations. Reverse the two return labels.
private def twice (f : Charged V L) : Charged V (L × L) := fun (v, i, j) ↦
  let (c, w, i') := f (v, i)
  let (d, u, j') := f (w, j)
  (c + d, u, j', i')

private def parallel (f : Charged V L) : Charged (V × V) (L × L) := fun ((v, w), i, j) ↦
  let (c, v', i') := f (v, i)
  let (d, w', j') := f (w, j)
  (c + d, (v', w'), i', j')

private def surround (H : RotationMap K L) (e : J ≃ K) (f : Charged V J) :
    Charged (V × K) (L × L) := fun ((v, k), i, j) ↦
  let (k', i') := H.rot (k, i)
  let (n, w, z) := f (v, e.symm k')
  let (l, j') := H.rot (e z, j)
  (1 + n + 1, (w, l), j', i')

private def tensorSelf (G : RotationMap V L) : RotationMap (V × V) (L × L) where
  rot p := (((G.rot (p.1.1, p.2.1)).1, (G.rot (p.1.2, p.2.2)).1),
    (G.rot (p.1.1, p.2.1)).2, (G.rot (p.1.2, p.2.2)).2)
  rot_rot := by rintro ⟨⟨a, b⟩, i, j⟩; simp [G.rot_rot]

private lemma twice_spec {f : Charged V L} {G : RotationMap V L} {n : ℕ} (h : Agrees f G n) :
    Agrees (twice f) G.square (n + n) := by rintro ⟨v, i, j⟩; simp [twice, h, square]

private lemma par_spec {f : Charged V L} {G : RotationMap V L} {n : ℕ} (h : Agrees f G n) :
    Agrees (parallel f) (tensorSelf G) (n + n) := by
  rintro ⟨⟨v, w⟩, i, j⟩; simp [parallel, tensorSelf, h]

private lemma surround_spec (H : RotationMap K L) (e : J ≃ K) {f : Charged V J}
    {G : RotationMap V J} {n : ℕ} (h : Agrees f G n) :
    Agrees (surround H e f) ((G.relabel e).zigzag H) (1 + n + 1) := by
  rintro ⟨⟨v, k⟩, i, j⟩
  simp [surround, h, relabel, zigzag]

/-- **Counted rotation for the squared zig-zag family.**
Fix a base rotation $H$ on $K$ with labels $L$, and a bijection $e:(L^2)^2\simeq K$ between
squared edge labels and cloud vertices. At level $t=0$ evaluate two consecutive base edges;
at level $t+1$ perform one base rotation, unpack through $e^{-1}$, evaluate two successive
level-$t$ rotations, pack the reversed return labels through $e$, and perform the final base
rotation. On any vertex and label pair this returns the number of base-oracle calls, the
neighbor and the reverse edge label. Tuple operations and the supplied bijection are uncharged.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.3, Construction 4.36, p. 113, and discussion after Proposition 4.37, p. 114: squaring uses
two previous rotations, surrounded by the zig and zag. Here a supplied four-label bijection
implements the rebundling and the evaluator returns the reverse label as well as the endpoint
and call count. -/
def evalSquaredFamily (H : RotationMap K L) (e : (L × L) × (L × L) ≃ K) :
    (t : ℕ) → (ZigZagFamilyVertex K t × (L × L)) → ℕ × (ZigZagFamilyVertex K t × (L × L))
  | 0 => twice (fun p ↦ (1, H.rot p))
  | t + 1 => surround H e (twice (evalSquaredFamily H e t))

/-- **Exact number of base calls and agreement with the merged family.**
For every base rotation $H$ on $K$ with labels $L$, rebundling bijection $e:(L^2)^2\simeq K$,
level $t\ge0$ and input $p$, the evaluator returns precisely the rotation of the squared
zig-zag family on $p$, including its reverse label. If it makes $C$ base calls, then
$C+2=2^{t+2}$. This counts the stated evaluator's calls, not a running-time or lower bound
for other algorithms. It needs no expansion hypothesis on the base.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.3, Discussion after Proposition 4.37, p. 114: the book bounds time by two recursive
evaluations plus bookkeeping. Here agreement with the ordinary family and C+2=2^(t+2) are proved
for zero-based t, counting only this evaluator's base calls. -/
theorem evalSquaredFamily_spec (H : RotationMap K L) (e : (L × L) × (L × L) ≃ K) (t : ℕ)
    (p : ZigZagFamilyVertex K t × (L × L)) :
    (evalSquaredFamily H e t p).2 = (zigzagFamily H e t).rot p ∧
      (evalSquaredFamily H e t p).1 + 2 = 2 ^ (t + 2) := by
  suffices h : ∃ n, Agrees (evalSquaredFamily H e t) (zigzagFamily H e t) n ∧ n + 2 = 2 ^ (t + 2) by
    obtain ⟨n, hn, hcount⟩ := h; rw [hn]; exact ⟨rfl, hcount⟩
  clear p
  induction t with
  | zero => exact ⟨2, twice_spec (G := H) (n := 1) (fun _ ↦ rfl), rfl⟩
  | succ t ih =>
    obtain ⟨n, hn, hcount⟩ := ih
    refine ⟨_, surround_spec H e (twice_spec hn), ?_⟩
    rw [pow_succ _ (t + 2), ← hcount]; omega

/-- **Vertex representation for the tensor-accelerated recurrence.**
Given a cloud type $K$, a level-zero vertex is one cloud symbol. A vertex at level $t+1$
consists of two level-$t$ vertices (the two coordinates of the tensor walk) and one additional
cloud symbol. This is an ordered representation, not an unordered pair.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.3, Construction 4.38, p. 114: the tensor step pairs two predecessor vertices before adding
a cloud coordinate. Here their order and the level-zero cloud type are made explicit in a
recursive vertex representation. -/
@[expose] def TensorFamilyVertex (K : Type*) : ℕ → Type _
  | 0 => K
  | t + 1 => (TensorFamilyVertex K t × TensorFamilyVertex K t) × K

/-- **Tensor-accelerated family as rotation maps.**
For a supplied base rotation $H$ on $K$ with labels $L$, identify the eight individual labels
of the squared tensor step with a cloud vertex through a supplied bijection $e$. Level zero is
$H^2$. At each successor take the coordinatewise tensor of the preceding rotation with itself,
square it, relabel through $e$, and zig-zag with $H$. Every level has label type $L^2$.
This defines rotation maps and does not assert a spectral bound or construct the base.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.3, Construction 4.38, p. 114: the book squares a self-tensor and zig-zags with a
(D⁸,D,7/8)-base. Here the actual rotation maps use a supplied eight-label bijection, without
constructing that base or asserting a tensor-family spectral bound. -/
def tensorSquaredFamily (H : RotationMap K L)
    (e : (((L × L) × (L × L)) × ((L × L) × (L × L))) ≃ K) :
    (t : ℕ) → RotationMap (TensorFamilyVertex K t) (L × L)
  | 0 => H.square
  | t + 1 => (((tensorSelf (tensorSquaredFamily H e t)).square).relabel e).zigzag H

/-- **Counted rotation for the tensor-accelerated family.**
For a base rotation $H$ on $K$ with labels $L$, and an eight-label rebundling bijection $e$ as
in the tensor-squared family, evaluate an edge at level $t$ given the vertex and the two
input labels. The two steps in the tensor square each run both component rotations. The
result records the number of base-oracle calls, the neighbor and the reverse edge label.
The charge excludes bookkeeping and is not a time bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.3, Construction 4.38 and following discussion, p. 114: Vadhan contrasts four recursive
evaluations with two in the ordinary family. This evaluator executes both tensor coordinates in
each squared step and charges only calls to the supplied base rotation. -/
def evalTensorFamily (H : RotationMap K L)
    (e : (((L × L) × (L × L)) × ((L × L) × (L × L))) ≃ K) :
    (t : ℕ) → (TensorFamilyVertex K t × (L × L)) → ℕ × (TensorFamilyVertex K t × (L × L))
  | 0 => twice (fun p ↦ (1, H.rot p))
  | t + 1 => surround H e (twice (parallel (evalTensorFamily H e t)))

/-- **Quadratic oracle-call count in the tensor vertex length.**
For every base rotation $H$ on $K$ with labels $L$, rebundling bijection $e$ from the eight
labels to $K$, level $t$ and input $p$, the counted evaluator returns the exact tensor-family
rotation on $p$. If $C$ is its charge and $b=2^{t+1}-1$ is the number of cloud symbols in a
vertex (the power is positive), then $3C+2=2(b+1)^2$. Thus doubling the predecessor count
per tensor step does not cause exponential cost in the *vertex representation length*. No
spectral assumption or claim about the cost of an individual base call is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.3, Discussion after Construction 4.38, p. 114: the book gives an asymptotic time estimate.
Here the evaluator is proved to return the tensor-family rotation, with exact count 3C+2=2(b+1)²
for b=2^(t+1)−1 cloud symbols, not a machine-time bound. -/
theorem evalTensorFamily_spec (H : RotationMap K L)
    (e : (((L × L) × (L × L)) × ((L × L) × (L × L))) ≃ K) (t : ℕ)
    (p : TensorFamilyVertex K t × (L × L)) :
    (evalTensorFamily H e t p).2 = (tensorSquaredFamily H e t).rot p ∧
      3 * (evalTensorFamily H e t p).1 + 2 = 2 * (2 ^ (t + 1)) ^ 2 := by
  suffices h : ∃ n, Agrees (evalTensorFamily H e t) (tensorSquaredFamily H e t) n ∧
      3 * n + 2 = 2 * (2 ^ (t + 1)) ^ 2 by
    obtain ⟨n, hn, hcount⟩ := h; rw [hn]; exact ⟨rfl, hcount⟩
  clear p
  induction t with
  | zero => exact ⟨2, twice_spec (G := H) (n := 1) (fun _ ↦ rfl), rfl⟩
  | succ t ih =>
    obtain ⟨n, hn, hcount⟩ := ih
    refine ⟨_, surround_spec H e (twice_spec (par_spec hn)), ?_⟩
    rw [pow_succ (n := t + 1), mul_pow]; omega

/-- **Flat storage for the tensor family's vertices.**
For any cloud type $K$ and zero-based level $t$, the ordered tensor-family vertex data are
bijective with strings of precisely $2^{t+1}-1$ cloud symbols (the power is at least one).
At a successor, concatenate the encodings of the two predecessors, then append the final
cloud symbol. Thus for finite $K$ there are $|K|^{2^{t+1}-1}$ vertices. The bijection does not
assume a spectral property of $K$ or require vertex enumeration.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.3, Construction 4.38, p. 114: the book describes doubly exponential vertex growth. Here a
concrete bijection flattens a zero-based level-t vertex into exactly 2^(t+1)−1 cloud symbols,
giving the exact finite cardinality. -/
@[expose] def tensorVertexCoordinates (K : Type*) : (t : ℕ) →
    TensorFamilyVertex K t ≃ (Fin (2 ^ (t + 1) - 1) → K)
  | 0 => (Equiv.funUnique (Fin 1) K).symm
  | t + 1 =>
    let n := 2 ^ (t + 1) - 1
    let join := ((tensorVertexCoordinates K t).prodCongr (tensorVertexCoordinates K t)).trans
      (Fin.appendEquiv n n)
    let pack := ((join.prodCongr (Equiv.refl K)).trans (Equiv.prodComm _ _)).trans
      (Fin.snocEquiv (fun _ : Fin (n + n + 1) ↦ K))
    have h : n + n + 1 = 2 ^ (t + 1 + 1) - 1 := by
      have := Nat.one_le_pow (t + 1) 2 (by decide)
      dsimp only [n]; rw [pow_succ _ (t + 1)]; omega
    pack.trans ((finCongr h).arrowCongr (Equiv.refl K))

/-- **Parameters of the evaluated ordinary family with a supplied good base.**
Let $H$ have a finite vertex set $K$ with decidable equality, a finite label set $L$ of
size $D$, a bijection from the four-label tuples to $K$, and normalized spectral parameter
at most $1/8$. For every level $t\ge0$, the squared zig-zag family evaluated above
has $D^{4(t+1)}$ vertices, $D^2$ edge labels and normalized spectral parameter at most $1/2$.
This specializes the existing family theorem; it does not construct the good base.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.3, Construction 4.36 and Proposition 4.37, pp. 113–114: a (D⁴,D,7/8)-base gives
(D^(4i),D²,1/2)-graphs. Here i=t+1; an existing family theorem gives the stated degree, size and
contraction bound from a supplied base with contraction at most 1/8. -/
theorem evaluatedFamily_parameters [Fintype K] [Fintype L] [DecidableEq K] (H : RotationMap K L)
    (e : ((L × L) × (L × L)) ≃ K) (hH : H.IsNDLambdaGraph (1 / 8)) (t : ℕ) :
    Fintype.card (ZigZagFamilyVertex K t) = Fintype.card L ^ (4 * (t + 1)) ∧
      Fintype.card (L × L) = Fintype.card L ^ 2 ∧ (zigzagFamily H e t).IsNDLambdaGraph (1 / 2) := by
  have hc : Fintype.card K = Fintype.card L ^ 4 := by
    rw [← Fintype.card_congr e]; simp [Fintype.card_prod]; ring
  refine ⟨by rw [card_zigzagFamilyVertex, hc, pow_mul], by simp [sq], ?_⟩
  exact (isNDLambdaGraph_zigzagFamily (hH.mono (by norm_num)) e t).mono (by norm_num)

end MathlibExt.Combinatorics.RotationMap
