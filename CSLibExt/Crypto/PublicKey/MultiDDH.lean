/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Averaging
public import CSLibExt.Crypto.Framework.Negligible
public import CSLibExt.Crypto.PublicKey.DDHRerandomization

/-!
# Multi-DDH from DDH

The setting is that of `ElGamal.ddhReal`, with more triples: `G` is a commutative group, `g ∈ G`,
exponents live in `ZMod q` for some `q ≠ 0` (`gpow g a = g ^ a.val`), and a distinguisher is a
deterministic function of its inputs and of uniform coins in a finite nonempty type `S`. For counts
`s` and `p`, a multi-DDH distinguisher `D` receives `u : Fin s → G` and `v w : Fin s → Fin p → G`.
The bounds need, as the rerandomization does, that `G` is finite of prime order `q` and generated
by `g`.

* `multiDDHReal q g D`: for uniform `α i`, `β i j` and coins, `D` receives `u i = g ^ α i`,
  `v i j = g ^ β i j` and `w i j = g ^ (α i * β i j)`. `multiDDHRand q g D` gives
  `w i j = g ^ γ i j` instead, for further uniform `γ i j`, and `multiDDHAdvantage q g D` is the
  absolute difference of the probabilities that `D` outputs `true` in the two experiments.
* `ddhOfMultiDDH q g D`: the DDH distinguisher that draws a hybrid index `k < max s 1` and runs `D`
  on rows that are random below `k` and real above `k`; row `k` is made from its triple
  `(X, Y, Z)` by `p` independent rerandomizations with first coordinate `X`
  (`DDHRerandomization.rerandomize`).
* `multiDDHAdvantage_le`:
  `multiDDHAdvantage q g D ≤ s * ElGamal.ddhAdvantage q g (ddhOfMultiDDH q g D) + s / q`.
* `multiDDH_hard_of_ddh` states the bound in each group of a prime-order group family, and the
  asymptotic statement: if `s n` is polynomially bounded, `1 / q` is negligible and DDH holds for an
  admissible class of DDH distinguishers containing the reductions, then every admissible family
  of multi-DDH distinguishers has negligible advantage.

**Efficiency.** As in `Framework.AsymptoticallySecure`, the classes of admissible families are
parameters, and there is no polynomial-time model. The hypothesis that the reduction maps
admissible families to admissible families stands for the efficiency of the reduction, which runs
the distinguisher once on `s (2 p + 1)` group elements that it computes with exponentiations.

## Implementation notes

Probabilities over uniform samples are written as Mathlib's averages `𝔼`. Hybrid `k` has rows
`i < k` random and rows `i ≥ k` real. With index `k`, the reduction run on a real DDH triple is
hybrid `k` (part (a) of `DDHRerandomization.rerandomize_spec`, applied to `p` independent
rerandomizations); run on a random triple, it is hybrid `k + 1` unless the triple is a
Diffie–Hellman triple, which has probability `1 / q` (part (b)). The average over `k` telescopes
with Mathlib's `Finset.sum_range_sub'`. The bound is proved in signed form: the multi-DDH
difference minus `s` times the DDH difference lies within `s / q`, and this form survives averaging
over the group descriptions of a family, which the asymptotic statement needs.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (Exercises 10.8, 10.11 and
  10.12, pp. 425–427)][boneh2023graduate]
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.MultiDDH

open Finset Cslib.Crypto.Framework
open scoped BigOperators
open Cslib.Probability.PMF (uniformOfFintype)
open Cslib.Crypto.PublicKey.DDHRerandomization (IsDHTriple rerandomize rerandomize_spec)

/-! ### Averages over finite types -/

-- Drawing `x` and then `α`, and replacing `α k` by `x`, draws `α` uniformly.
private theorem expect_update {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M] [Nonempty M]
    (k : ι) (f : (ι → M) → ℝ) :
    (𝔼 x : M, 𝔼 α : ι → M, f (Function.update α k x)) = 𝔼 α, f α := by
  let e : M × (ι → M) ≃ (ι → M) × M :=
    { toFun := fun xα => (Function.update xα.2 k xα.1, xα.2 k)
      invFun := fun αa => (αa.1 k, Function.update αa.1 k αa.2)
      left_inv := fun xα => by simp
      right_inv := fun αa => by simp }
  calc (𝔼 x : M, 𝔼 α : ι → M, f (Function.update α k x))
      = 𝔼 xα : M × (ι → M), f (Function.update xα.2 k xα.1) := by
        rw [← Finset.univ_product_univ, Finset.expect_product]
    _ = 𝔼 αa : (ι → M) × M, f αa.1 := Fintype.expect_equiv e _ _ fun _ => rfl
    _ = 𝔼 α, f α := by
        rw [← Finset.univ_product_univ, Finset.expect_product]
        simp only [Fintype.expect_const]

-- The success probability of a test of a uniform sample is the average of its indicator.
private theorem winProb_map_uniformOfFintype {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → Bool) :
    winProb ((uniformOfFintype Ω).map f) = 𝔼 ω : Ω, if f ω then 1 else 0 := by
  rw [winProb_map_uniform, Fintype.expect_eq_sum_div_card, Finset.sum_boole]

-- The average of `f ∘ φ` over `Ω` is the mean of `f` under the image of the uniform law by `φ`.
private theorem expect_comp_eq_sum {Ω X : Type*} [Fintype Ω] [Nonempty Ω] [Fintype X]
    (φ : Ω → X) (f : X → ℝ) :
    (𝔼 ω : Ω, f (φ ω)) = ∑ x, ((uniformOfFintype Ω).map φ x).toReal * f x := by
  classical
  have hmap (x : X) : ((uniformOfFintype Ω).map φ x).toReal =
      ∑ ω, if x = φ ω then (Fintype.card Ω : ℝ)⁻¹ else 0 := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun ω _ => by split_ifs <;> simp]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> simp [Cslib.Probability.PMF.uniformOfFintype_apply]
  simp only [hmap, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

-- Two maps with the same image of the uniform law have the same averages.
private theorem expect_comp_eq_of_map_eq {Ω Ω' X : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Ω']
    [Nonempty Ω'] [Finite X] {φ : Ω → X} {ψ : Ω' → X}
    (h : (uniformOfFintype Ω).map φ = (uniformOfFintype Ω').map ψ) (f : X → ℝ) :
    (𝔼 ω : Ω, f (φ ω)) = 𝔼 ω : Ω', f (ψ ω) := by
  have := Fintype.ofFinite X
  rw [expect_comp_eq_sum, expect_comp_eq_sum, h]

-- Splitting off the first of `p + 1` independent draws.
private theorem expect_pi_succ {Ω X : Type*} [Fintype Ω] (p : ℕ) (χ : Ω → X)
    (F : (Fin (p + 1) → X) → ℝ) :
    (𝔼 ω : Fin (p + 1) → Ω, F fun j => χ (ω j)) =
      𝔼 a : Ω, 𝔼 ω : Fin p → Ω, F (Fin.cons (χ a) fun j => χ (ω j)) := by
  rw [← Fintype.expect_equiv (Fin.consEquiv fun _ => Ω)
      (fun x => F fun j => χ (Fin.consEquiv (fun _ => Ω) x j)) (fun ω => F fun j => χ (ω j))
      fun _ => rfl,
    ← Finset.univ_product_univ, Finset.expect_product]
  congr 1; funext a; congr 1; funext ω; congr 1; funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [Fin.consEquiv]

-- The same holds coordinatewise for `p` independent draws.
private theorem expect_pi_comp_eq_of_map_eq {Ω Ω' X : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Ω']
    [Nonempty Ω'] [Finite X] {φ : Ω → X} {ψ : Ω' → X}
    (h : (uniformOfFintype Ω).map φ = (uniformOfFintype Ω').map ψ) :
    ∀ (p : ℕ) (F : (Fin p → X) → ℝ), (𝔼 ω : Fin p → Ω, F fun j => φ (ω j)) =
      𝔼 ω : Fin p → Ω', F fun j => ψ (ω j)
  | 0, F => by
    have h0 (v : Fin 0 → X) : F v = F Fin.elim0 := congrArg F (Subsingleton.elim _ _)
    simp only [h0, Fintype.expect_const]
  | p + 1, F => by
    rw [expect_pi_succ p φ F, expect_pi_succ p ψ F]
    calc (𝔼 a : Ω, 𝔼 ω : Fin p → Ω, F (Fin.cons (φ a) fun j => φ (ω j)))
        = 𝔼 a : Ω, 𝔼 ω : Fin p → Ω', F (Fin.cons (φ a) fun j => ψ (ω j)) := by
          congr 1; funext a
          exact expect_pi_comp_eq_of_map_eq h p fun v => F (Fin.cons (φ a) v)
      _ = 𝔼 a : Ω', 𝔼 ω : Fin p → Ω', F (Fin.cons (ψ a) fun j => ψ (ω j)) :=
          expect_comp_eq_of_map_eq h fun x =>
            𝔼 ω : Fin p → Ω', F (Fin.cons x fun j => ψ (ω j))

-- Two coordinates of a uniform draw replaced as in `expect_update`, for the real hybrid step.
private theorem expect_reparam₂ {M₁ M₂ C S' : Type*} [Fintype M₁] [Nonempty M₁] [Fintype M₂]
    [Nonempty M₂] [Fintype C] [Fintype S'] {s : ℕ} (k : Fin s)
    (Ψ : (Fin s → M₁) → (Fin s → M₂) → C → S' → ℝ) :
    (𝔼 x : M₁, 𝔼 r : M₂, 𝔼 α : Fin s → M₁, 𝔼 β : Fin s → M₂,
      𝔼 γ : C, 𝔼 c : S', Ψ (Function.update α k x) (Function.update β k r) γ c) =
      𝔼 α : Fin s → M₁, 𝔼 β : Fin s → M₂, 𝔼 γ : C, 𝔼 c : S', Ψ α β γ c := by
  calc _ = 𝔼 x : M₁, 𝔼 α : Fin s → M₁, 𝔼 r : M₂, 𝔼 β : Fin s → M₂,
        𝔼 γ : C, 𝔼 c : S', Ψ (Function.update α k x) (Function.update β k r) γ c := by
        congr 1; funext x; exact Finset.expect_comm _ _ _
    _ = 𝔼 x : M₁, 𝔼 α : Fin s → M₁, 𝔼 β : Fin s → M₂,
        𝔼 γ : C, 𝔼 c : S', Ψ (Function.update α k x) β γ c := by
        congr 1; funext x; congr 1; funext α
        exact expect_update k fun β => 𝔼 γ : C, 𝔼 c : S', Ψ (Function.update α k x) β γ c
    _ = _ := expect_update k fun α => 𝔼 β : Fin s → M₂, 𝔼 γ : C, 𝔼 c : S', Ψ α β γ c

-- Three coordinates of a uniform draw replaced as in `expect_update`, for the random hybrid step.
private theorem expect_reparam₃ {M₁ M₂ S' : Type*} [Fintype M₁] [Nonempty M₁] [Fintype M₂]
    [Nonempty M₂] [Fintype S'] {s : ℕ} (k : Fin s)
    (Ψ : (Fin s → M₁) → (Fin s → M₂) → (Fin s → M₂) → S' → ℝ) :
    (𝔼 x : M₁, 𝔼 b : M₂, 𝔼 e : M₂, 𝔼 α : Fin s → M₁,
      𝔼 β : Fin s → M₂, 𝔼 γ : Fin s → M₂, 𝔼 c : S',
        Ψ (Function.update α k x) (Function.update β k b) (Function.update γ k e) c) =
      𝔼 α : Fin s → M₁, 𝔼 β : Fin s → M₂, 𝔼 γ : Fin s → M₂, 𝔼 c : S', Ψ α β γ c := by
  calc _ = 𝔼 x : M₁, 𝔼 α : Fin s → M₁, 𝔼 b : M₂, 𝔼 β : Fin s → M₂,
        𝔼 e : M₂, 𝔼 γ : Fin s → M₂, 𝔼 c : S',
          Ψ (Function.update α k x) (Function.update β k b) (Function.update γ k e) c := by
        congr 1; funext x
        refine (congrArg Finset.univ.expect (funext fun b => Finset.expect_comm _ _ _)).trans ?_
        refine (Finset.expect_comm _ _ _).trans ?_
        exact congrArg Finset.univ.expect (funext fun α =>
          congrArg Finset.univ.expect (funext fun b => Finset.expect_comm _ _ _))
    _ = 𝔼 x : M₁, 𝔼 α : Fin s → M₁, 𝔼 b : M₂, 𝔼 β : Fin s → M₂,
        𝔼 γ : Fin s → M₂, 𝔼 c : S',
          Ψ (Function.update α k x) (Function.update β k b) γ c := by
        congr 1; funext x; congr 1; funext α; congr 1; funext b; congr 1; funext β
        exact expect_update k fun γ => 𝔼 c : S',
          Ψ (Function.update α k x) (Function.update β k b) γ c
    _ = 𝔼 x : M₁, 𝔼 α : Fin s → M₁, 𝔼 β : Fin s → M₂,
        𝔼 γ : Fin s → M₂, 𝔼 c : S', Ψ (Function.update α k x) β γ c := by
        congr 1; funext x; congr 1; funext α
        exact expect_update k fun β => 𝔼 γ : Fin s → M₂, 𝔼 c : S',
          Ψ (Function.update α k x) β γ c
    _ = _ := expect_update k fun α => 𝔼 β : Fin s → M₂, 𝔼 γ : Fin s → M₂, 𝔼 c : S', Ψ α β γ c

-- Moving the third of three iterated averages to the front.
private theorem expect_swap₃ {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (F : A → B → C → ℝ) :
    (𝔼 a : A, 𝔼 b : B, 𝔼 c : C, F a b c) = 𝔼 c : C, 𝔼 a : A, 𝔼 b : B, F a b c := by
  calc _ = 𝔼 a : A, 𝔼 c : C, 𝔼 b : B, F a b c :=
        congrArg Finset.univ.expect (funext fun a => Finset.expect_comm _ _ fun b c => F a b c)
    _ = _ := Finset.expect_comm _ _ fun a c => 𝔼 b : B, F a b c

-- Moving the fourth of four iterated averages to the front.
private theorem expect_swap₄ {A B C E : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype E]
    (F : A → B → C → E → ℝ) :
    (𝔼 a : A, 𝔼 b : B, 𝔼 c : C, 𝔼 e : E, F a b c e) =
      𝔼 e : E, 𝔼 a : A, 𝔼 b : B, 𝔼 c : C, F a b c e := by
  calc _ = 𝔼 a : A, 𝔼 e : E, 𝔼 b : B, 𝔼 c : C, F a b c e :=
        congrArg Finset.univ.expect (funext fun a => expect_swap₃ fun b c e => F a b c e)
    _ = _ := Finset.expect_comm _ _ fun a e => 𝔼 b : B, 𝔼 c : C, F a b c e

/-! ### The multi-DDH experiments -/

-- `max n 1` is positive, so the hybrid indices below it form a nonempty type of coins.
instance instNeZeroMaxOne (n : ℕ) : NeZero (max n 1) := ⟨by omega⟩

section Experiments

variable {G : Type*} [CommGroup G] (q : ℕ) (g : G) {s p : ℕ} {S : Type*}

/-- **DDH distinguisher from a multi-DDH distinguisher.** Let $G$ be a commutative group,
$g \in G$ and $q \in \mathbb{N}$, and for $h \in G$ and $a \in \mathbb{Z}/q$ write $h^a$ for $h^m$,
where $m$ is the natural-number value of $a$: its representative in $\{0, \dots, q - 1\}$ when
$q \ge 1$, and $|a|$ when $q = 0$ (in which case $\mathbb{Z}/q = \mathbb{Z}$). Let
$s, p \in \mathbb{N}$, and let $A$ be a multi-DDH distinguisher, mapping families
$u = (u_i)_{i < s}$, $v = (v_{ij})$ and $w = (w_{ij})$ of elements of $G$, indexed by $i < s$ and
$j < p$, and coins in a set $S$ to a bit. The DDH distinguisher $B(A)$ made from $A$ maps
$X, Y, Z \in G$ and coins $(k, (\sigma_j, \tau_j)_{j < p}, \alpha, \beta, \gamma, c)$, where
$k < \max(s, 1)$, $\sigma_j, \tau_j \in \mathbb{Z}/q$, $\alpha = (\alpha_i)_{i < s}$,
$\beta = (\beta_{ij})$ and $\gamma = (\gamma_{ij})$ have entries in $\mathbb{Z}/q$, and $c \in S$,
to the bit $A(u, v, w, c)$, where row $k$ is $u_k = X$, $v_{kj} = g^{\sigma_j} Y^{\tau_j}$ and
$w_{kj} = X^{\sigma_j} Z^{\tau_j}$, a row $i < k$ is $u_i = g^{\alpha_i}$,
$v_{ij} = g^{\beta_{ij}}$ and $w_{ij} = g^{\gamma_{ij}}$, and a row $i > k$ is
$u_i = g^{\alpha_i}$, $v_{ij} = g^{\beta_{ij}}$ and $w_{ij} = g^{\alpha_i \beta_{ij}}$, with
$\alpha_i \beta_{ij}$ the product in $\mathbb{Z}/q$. For $s = 0$ there is no row $k$, and $B(A)$
outputs $A$ on empty families, whatever $X$, $Y$ and $Z$; for $p = 0$ the families $v$ and $w$ are
empty, and $B(A)$ does not use $Y$ and $Z$.

Source: introduced here; it follows the hybrid argument suggested in [D. Boneh and V. Shoup,
*A Graduate Course in Applied Cryptography* (Exercise 10.12, p. 427)][boneh2023graduate], with the
rerandomization of [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*
(Exercise 10.8, p. 425)][boneh2023graduate] in row $k$. -/
def ddhOfMultiDDH (D : (Fin s → G) → (Fin s → Fin p → G) → (Fin s → Fin p → G) → S → Bool) :
    G → G → G → Fin (max s 1) × (Fin p → ZMod q × ZMod q) × (Fin s → ZMod q) ×
      (Fin s → Fin p → ZMod q) × (Fin s → Fin p → ZMod q) × S → Bool :=
  fun u v w t =>
    D (fun i => if (i : ℕ) = t.1 then u else gpow g (t.2.2.1 i))
      (fun i j => if (i : ℕ) = t.1 then gpow g (t.2.1 j).1 * gpow v (t.2.1 j).2
        else gpow g (t.2.2.2.1 i j))
      (fun i j => if (i : ℕ) = t.1 then gpow u (t.2.1 j).1 * gpow w (t.2.1 j).2
        else if (i : ℕ) < t.1 then gpow g (t.2.2.2.2.1 i j)
        else gpow g (t.2.2.1 i * t.2.2.2.1 i j))
      t.2.2.2.2.2

variable [NeZero q] [Fintype S] [Nonempty S]

/-- **Real multi-DDH experiment.** Let $G$ be a commutative group, $g \in G$ and $q \ge 1$, and
for $h \in G$ and $a \in \mathbb{Z}/q$ write $h^a$ for $h^{\bar a}$, where $\bar a$ is the
representative of $a$ in $\{0, \dots, q - 1\}$. Let $s, p \in \mathbb{N}$, and let $A$ be a
distinguisher that maps families $u = (u_i)_{i < s}$, $v = (v_{ij})$ and $w = (w_{ij})$ of
elements of $G$, indexed by $i < s$ and $j < p$, and coins in a finite nonempty set $S$ to a bit.
The real multi-DDH experiment draws $\alpha_i, \beta_{ij} \in \mathbb{Z}/q$ for $i < s$ and
$j < p$ and coins $c \in S$ independently and uniformly, and outputs the distribution of the bit
$A(u, v, w, c)$ for $u_i = g^{\alpha_i}$, $v_{ij} = g^{\beta_{ij}}$ and
$w_{ij} = g^{\alpha_i \beta_{ij}}$, where $\alpha_i \beta_{ij}$ is the product in $\mathbb{Z}/q$.
For $s = 0$ or $p = 0$ the family $w$ is empty, and the experiment coincides with the random
multi-DDH experiment, in which $w_{ij} = g^{\gamma_{ij}}$ for further independent uniform
$\gamma_{ij} \in \mathbb{Z}/q$.

Source: the distribution $D$ of [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*
(Exercise 10.11, p. 426)][boneh2023graduate], stated there for positive counts and a cyclic group
of prime order $q$ generated by $g$. -/
noncomputable def multiDDHReal
    (D : (Fin s → G) → (Fin s → Fin p → G) → (Fin s → Fin p → G) → S → Bool) : PMF Bool :=
  (uniformOfFintype ((Fin s → ZMod q) × (Fin s → Fin p → ZMod q) × S)).map fun ω =>
    D (fun i => gpow g (ω.1 i)) (fun i j => gpow g (ω.2.1 i j))
      (fun i j => gpow g (ω.1 i * ω.2.1 i j)) ω.2.2

/-- **Random multi-DDH experiment.** Let $G$ be a commutative group, $g \in G$ and $q \ge 1$, and
for $h \in G$ and $a \in \mathbb{Z}/q$ write $h^a$ for $h^{\bar a}$, where $\bar a$ is the
representative of $a$ in $\{0, \dots, q - 1\}$. Let $s, p \in \mathbb{N}$, and let $A$ be a
distinguisher that maps families $u = (u_i)_{i < s}$, $v = (v_{ij})$ and $w = (w_{ij})$ of
elements of $G$, indexed by $i < s$ and $j < p$, and coins in a finite nonempty set $S$ to a bit.
The random multi-DDH experiment draws $\alpha_i, \beta_{ij}, \gamma_{ij} \in \mathbb{Z}/q$ for
$i < s$ and $j < p$ and coins $c \in S$ independently and uniformly, and outputs the distribution
of the bit $A(u, v, w, c)$ for $u_i = g^{\alpha_i}$, $v_{ij} = g^{\beta_{ij}}$ and
$w_{ij} = g^{\gamma_{ij}}$. For $s = 0$ or $p = 0$ the family $w$ is empty, and the experiment
coincides with the real multi-DDH experiment, in which $w_{ij} = g^{\alpha_i \beta_{ij}}$.

Source: the distribution $R$ of [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*
(Exercise 10.11, p. 426)][boneh2023graduate], stated there for positive counts and a cyclic group
of prime order $q$ generated by $g$. -/
noncomputable def multiDDHRand
    (D : (Fin s → G) → (Fin s → Fin p → G) → (Fin s → Fin p → G) → S → Bool) : PMF Bool :=
  (uniformOfFintype
      ((Fin s → ZMod q) × (Fin s → Fin p → ZMod q) × (Fin s → Fin p → ZMod q) × S)).map fun ω =>
    D (fun i => gpow g (ω.1 i)) (fun i j => gpow g (ω.2.1 i j))
      (fun i j => gpow g (ω.2.2.1 i j)) ω.2.2.2

/-- **Advantage of a multi-DDH distinguisher.** Let $G$ be a commutative group, $g \in G$ and
$q \ge 1$, let $s, p \in \mathbb{N}$, and let $A$ be a distinguisher that maps families
$u = (u_i)_{i < s}$, $v = (v_{ij})$ and $w = (w_{ij})$ of elements of $G$, indexed by $i < s$ and
$j < p$, and coins in a finite nonempty set $S$ to a bit. The multi-DDH advantage of $A$ is the
real number $|p_{\mathrm{real}} - p_{\mathrm{rand}}|$, where $p_{\mathrm{real}}$ and
$p_{\mathrm{rand}}$ are the probabilities that $A$ outputs true in the real and in the random
multi-DDH experiment for $g$ with exponents in $\mathbb{Z}/q$: for
$\alpha_i, \beta_{ij}, \gamma_{ij} \in \mathbb{Z}/q$ and coins drawn independently and uniformly,
$A$ receives $u_i = g^{\alpha_i}$ and $v_{ij} = g^{\beta_{ij}}$ in both, and
$w_{ij} = g^{\alpha_i \beta_{ij}}$ in the real one and $w_{ij} = g^{\gamma_{ij}}$ in the random one,
where a power $g^a$ with $a \in \mathbb{Z}/q$ means $g^{\bar a}$ for the representative $\bar a$ of
$a$ in $\{0, \dots, q - 1\}$. For $s = 0$ or $p = 0$ the family $w$ is empty, the two experiments
coincide, and the advantage is $0$.

Source: the advantage $\mathrm{Distadv}[A, D, R]$ of [D. Boneh and V. Shoup, *A Graduate Course in
Applied Cryptography* (Exercise 10.11, p. 426)][boneh2023graduate], defined in [D. Boneh and
V. Shoup, *A Graduate Course in Applied Cryptography* (Attack Game 3.3, p. 82)][boneh2023graduate].
-/
noncomputable def multiDDHAdvantage
    (D : (Fin s → G) → (Fin s → Fin p → G) → (Fin s → Fin p → G) → S → Bool) : ℝ :=
  |(multiDDHReal q g D true).toReal - (multiDDHRand q g D true).toReal|

variable (D : (Fin s → G) → (Fin s → Fin p → G) → (Fin s → Fin p → G) → S → Bool)

-- The `k`-th hybrid, as an average: rows `i < k` random, rows `i ≥ k` real.
private noncomputable def hybrid (k : ℕ) : ℝ :=
  𝔼 α : Fin s → ZMod q, 𝔼 β : Fin s → Fin p → ZMod q,
    𝔼 γ : Fin s → Fin p → ZMod q, 𝔼 c : S,
      if D (fun i => gpow g (α i)) (fun i j => gpow g (β i j))
        (fun i j => if (i : ℕ) < k then gpow g (γ i j) else gpow g (α i * β i j)) c then 1 else 0

private theorem winProb_multiDDHReal : winProb (multiDDHReal q g D) = hybrid q g D 0 := by
  simp only [multiDDHReal, winProb_map_uniformOfFintype, ← Finset.univ_product_univ,
    Finset.expect_product, hybrid, Nat.not_lt_zero, ite_false, Fintype.expect_const]

private theorem winProb_multiDDHRand : winProb (multiDDHRand q g D) = hybrid q g D s := by
  simp only [multiDDHRand, winProb_map_uniformOfFintype, ← Finset.univ_product_univ,
    Finset.expect_product, hybrid, Fin.is_lt, ite_true]

end Experiments

/-! ### The reduction runs the hybrids -/

section Reduction

variable {G : Type*} [CommGroup G] [Fintype G] {q : ℕ} [Fact q.Prime] {g : G} {s p : ℕ}
  {S : Type*} [Fintype S] [Nonempty S]

omit [Nonempty S] in
-- In the real DDH experiment, the reduction with hybrid index `k < s` runs hybrid `k`.
private theorem expect_real_eq_hybrid (hgen : ∀ x : G, x ∈ Subgroup.zpowers g)
    (hcard : Fintype.card G = q)
    (D : (Fin s → G) → (Fin s → Fin p → G) → (Fin s → Fin p → G) → S → Bool)
    (k : Fin (max s 1)) (hk : (k : ℕ) < s) :
    (𝔼 x : ZMod q, 𝔼 y : ZMod q, 𝔼 στ : Fin p → ZMod q × ZMod q,
      𝔼 α : Fin s → ZMod q, 𝔼 β : Fin s → Fin p → ZMod q,
        𝔼 γ : Fin s → Fin p → ZMod q, 𝔼 c : S,
          if ddhOfMultiDDH q g D (gpow g x) (gpow g y) (gpow g (x * y)) (k, στ, α, β, γ, c)
          then 1 else 0) = hybrid q g D k := by
  have hg : g ^ q = 1 := hcard ▸ pow_card_eq_one
  set k' : Fin s := ⟨k, hk⟩ with hk'def
  have hk' (i : Fin s) : (i : ℕ) = k ↔ i = k' := by simp [k', Fin.ext_iff]
  have hkk : (k' : ℕ) = k := rfl
  let F (x : ZMod q) (pr : Fin p → G × G) : ℝ :=
    𝔼 α : Fin s → ZMod q, 𝔼 β : Fin s → Fin p → ZMod q,
      𝔼 γ : Fin s → Fin p → ZMod q, 𝔼 c : S,
        if D (fun i => if (i : ℕ) = k then gpow g x else gpow g (α i))
          (fun i j => if (i : ℕ) = k then (pr j).1 else gpow g (β i j))
          (fun i j => if (i : ℕ) = k then (pr j).2
            else if (i : ℕ) < k then gpow g (γ i j) else gpow g (α i * β i j)) c then 1 else 0
  let Ψ (α : Fin s → ZMod q) (β γ : Fin s → Fin p → ZMod q) (c : S) : ℝ :=
    if D (fun i => gpow g (α i)) (fun i j => gpow g (β i j))
      (fun i j => if (i : ℕ) < k then gpow g (γ i j) else gpow g (α i * β i j)) c then 1 else 0
  have step (x y : ZMod q) :
      (𝔼 στ : Fin p → ZMod q × ZMod q, F x fun j =>
        (gpow g (στ j).1 * gpow (gpow g y) (στ j).2,
          gpow (gpow g x) (στ j).1 * gpow (gpow g (x * y)) (στ j).2)) =
        𝔼 r : Fin p → ZMod q, F x fun j => (gpow g (r j), gpow (gpow g x) (r j)) := by
    refine expect_pi_comp_eq_of_map_eq (φ := fun st : ZMod q × ZMod q =>
      (gpow g st.1 * gpow (gpow g y) st.2, gpow (gpow g x) st.1 * gpow (gpow g (x * y)) st.2))
      (ψ := fun r : ZMod q => (gpow g r, gpow (gpow g x) r)) ?_ p (F x)
    have h := congrArg (PMF.map fun t : G × G × G => (t.2.1, t.2.2))
      ((rerandomize_spec hgen hcard).1 (gpow g x) (gpow g y) (gpow g (x * y))
        ⟨x, y, rfl, rfl, rfl⟩)
    rwa [rerandomize, PMF.map_comp, PMF.map_comp, PMF.map_comp] at h
  have hpt (x : ZMod q) (r : Fin p → ZMod q) (α : Fin s → ZMod q)
      (β γ : Fin s → Fin p → ZMod q) (c : S) :
      (if D (fun i => if (i : ℕ) = k then gpow g x else gpow g (α i))
          (fun i j => if (i : ℕ) = k then gpow g (r j) else gpow g (β i j))
          (fun i j => if (i : ℕ) = k then gpow (gpow g x) (r j)
            else if (i : ℕ) < k then gpow g (γ i j) else gpow g (α i * β i j)) c
        then (1 : ℝ) else 0) = Ψ (Function.update α k' x) (Function.update β k' r) γ c := by
    have hU : (fun i : Fin s => if (i : ℕ) = k then gpow g x else gpow g (α i)) =
        fun i => gpow g (Function.update α k' x i) := by
      funext i
      by_cases hi : i = k'
      · subst hi; simp [hkk]
      · simp [(hk' i).not.2 hi, Function.update_of_ne hi]
    have hV : (fun (i : Fin s) (j : Fin p) =>
        if (i : ℕ) = k then gpow g (r j) else gpow g (β i j)) =
        fun i j => gpow g (Function.update β k' r i j) := by
      funext i j
      by_cases hi : i = k'
      · subst hi; simp [hkk]
      · simp [(hk' i).not.2 hi, Function.update_of_ne hi]
    have hW : (fun (i : Fin s) (j : Fin p) => if (i : ℕ) = k then gpow (gpow g x) (r j)
        else if (i : ℕ) < k then gpow g (γ i j) else gpow g (α i * β i j)) =
        fun (i : Fin s) (j : Fin p) => if (i : ℕ) < k then gpow g (γ i j)
          else gpow g (Function.update α k' x i * Function.update β k' r i j) := by
      funext i j
      by_cases hi : i = k'
      · subst hi; simp [hkk, gpow_mul hg]
      · simp [(hk' i).not.2 hi, Function.update_of_ne hi]
    simp only [Ψ, hU, hV, hW]
  calc _ = 𝔼 x : ZMod q, 𝔼 _ : ZMod q, 𝔼 r : Fin p → ZMod q,
        F x fun j => (gpow g (r j), gpow (gpow g x) (r j)) := by
        congr 1; funext x; congr 1; funext y; exact step x y
    _ = 𝔼 x : ZMod q, 𝔼 r : Fin p → ZMod q,
        F x fun j => (gpow g (r j), gpow (gpow g x) (r j)) := by
        congr 1; funext x; exact Fintype.expect_const _
    _ = 𝔼 x : ZMod q, 𝔼 r : Fin p → ZMod q, 𝔼 α : Fin s → ZMod q,
        𝔼 β : Fin s → Fin p → ZMod q, 𝔼 γ : Fin s → Fin p → ZMod q,
          𝔼 c : S, Ψ (Function.update α k' x) (Function.update β k' r) γ c := by
        simp only [F, hpt]
    _ = hybrid q g D k := expect_reparam₂ k' Ψ

-- In the random DDH experiment, the reduction with hybrid index `k < s` runs hybrid `k + 1`,
-- except when the random triple is a Diffie–Hellman triple, which has probability `1 / q`.
private theorem abs_expect_rand_sub_hybrid_le (hgen : ∀ x : G, x ∈ Subgroup.zpowers g)
    (hcard : Fintype.card G = q)
    (D : (Fin s → G) → (Fin s → Fin p → G) → (Fin s → Fin p → G) → S → Bool)
    (k : Fin (max s 1)) (hk : (k : ℕ) < s) :
    |(𝔼 x : ZMod q, 𝔼 y : ZMod q, 𝔼 z : ZMod q,
      𝔼 στ : Fin p → ZMod q × ZMod q, 𝔼 α : Fin s → ZMod q,
        𝔼 β : Fin s → Fin p → ZMod q, 𝔼 γ : Fin s → Fin p → ZMod q,
          𝔼 c : S,
            if ddhOfMultiDDH q g D (gpow g x) (gpow g y) (gpow g z) (k, στ, α, β, γ, c)
            then 1 else 0) - hybrid q g D (k + 1)| ≤ 1 / q := by
  set k' : Fin s := ⟨k, hk⟩ with hk'def
  have hk' (i : Fin s) : (i : ℕ) = k ↔ i = k' := by simp [k', Fin.ext_iff]
  have hkk : (k' : ℕ) = k := rfl
  have hinj : Function.Injective (gpow g : ZMod q → G) := fun a b hab =>
    (gpowEquiv hgen hcard).injective (by simpa only [gpowEquiv_apply] using hab)
  let F (x : ZMod q) (pr : Fin p → G × G) : ℝ :=
    𝔼 α : Fin s → ZMod q, 𝔼 β : Fin s → Fin p → ZMod q,
      𝔼 γ : Fin s → Fin p → ZMod q, 𝔼 c : S,
        if D (fun i => if (i : ℕ) = k then gpow g x else gpow g (α i))
          (fun i j => if (i : ℕ) = k then (pr j).1 else gpow g (β i j))
          (fun i j => if (i : ℕ) = k then (pr j).2
            else if (i : ℕ) < k then gpow g (γ i j) else gpow g (α i * β i j)) c then 1 else 0
  have hF0 (x : ZMod q) (pr : Fin p → G × G) : 0 ≤ F x pr :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl
  have hF1 (x : ZMod q) (pr : Fin p → G × G) : F x pr ≤ 1 :=
    expect_le univ_nonempty fun _ _ => expect_le univ_nonempty fun _ _ =>
      expect_le univ_nonempty fun _ _ => expect_le univ_nonempty fun _ _ =>
        ite_le_one le_rfl zero_le_one
  let K (x : ZMod q) : ℝ :=
    𝔼 bc : Fin p → ZMod q × ZMod q, F x fun j => (gpow g (bc j).1, gpow g (bc j).2)
  let Ψ (α : Fin s → ZMod q) (β γ : Fin s → Fin p → ZMod q) (c : S) : ℝ :=
    if D (fun i => gpow g (α i)) (fun i j => gpow g (β i j))
      (fun i j => if (i : ℕ) < k + 1 then gpow g (γ i j) else gpow g (α i * β i j)) c
    then 1 else 0
  -- For a triple that is not a Diffie–Hellman triple, the rerandomized pairs are uniform.
  have step (x y z : ZMod q) (hz : z ≠ x * y) :
      (𝔼 στ : Fin p → ZMod q × ZMod q, F x fun j =>
        (gpow g (στ j).1 * gpow (gpow g y) (στ j).2,
          gpow (gpow g x) (στ j).1 * gpow (gpow g z) (στ j).2)) = K x := by
    refine expect_pi_comp_eq_of_map_eq (φ := fun st : ZMod q × ZMod q =>
      (gpow g st.1 * gpow (gpow g y) st.2, gpow (gpow g x) st.1 * gpow (gpow g z) st.2))
      (ψ := fun bc : ZMod q × ZMod q => (gpow g bc.1, gpow g bc.2)) ?_ p (F x)
    have hnot : ¬ IsDHTriple q g (gpow g x) (gpow g y) (gpow g z) := by
      rintro ⟨a, b, ha, hb, hc⟩
      exact hz (by rw [hinj hc, ← hinj ha, ← hinj hb])
    have hu : (uniformOfFintype (ZMod q × ZMod q)).map
        (fun bc : ZMod q × ZMod q => (gpow g bc.1, gpow g bc.2)) = uniformOfFintype (G × G) := by
      rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv
        ((gpowEquiv hgen hcard).prodCongr (gpowEquiv hgen hcard))]
      congr 1
      funext bc
      ext <;> simp
    rw [hu]
    exact (rerandomize_spec hgen hcard).2.1 _ _ _ hnot
  have hK0 (x : ZMod q) : 0 ≤ K x := expect_nonneg fun _ _ => hF0 _ _
  have hK1 (x : ZMod q) : K x ≤ 1 := expect_le univ_nonempty fun _ _ => hF1 _ _
  have hbound (x y z : ZMod q) :
      |(𝔼 στ : Fin p → ZMod q × ZMod q, F x fun j =>
        (gpow g (στ j).1 * gpow (gpow g y) (στ j).2,
          gpow (gpow g x) (στ j).1 * gpow (gpow g z) (στ j).2)) - K x| ≤
        if z = x * y then 1 else 0 := by
    by_cases hz : z = x * y
    · have hite : (if z = x * y then (1 : ℝ) else 0) = 1 := by simp [hz]
      rw [hite]
      have h0 := expect_nonneg (s := (univ : Finset (Fin p → ZMod q × ZMod q))) fun στ _ =>
        hF0 x fun j =>
        (gpow g (στ j).1 * gpow (gpow g y) (στ j).2,
          gpow (gpow g x) (στ j).1 * gpow (gpow g z) (στ j).2)
      have h1 := expect_le (s := (univ : Finset (Fin p → ZMod q × ZMod q))) univ_nonempty
        fun στ _ => hF1 x fun j =>
        (gpow g (στ j).1 * gpow (gpow g y) (στ j).2,
          gpow (gpow g x) (στ j).1 * gpow (gpow g z) (στ j).2)
      exact abs_sub_le_iff.2 ⟨by linarith [hK0 x], by linarith [hK1 x]⟩
    · simp only [hz, ite_false, step x y z hz, sub_self, abs_zero, le_refl]
  -- Hybrid `k + 1` is the average of `K`.
  have hpt (x : ZMod q) (b e : Fin p → ZMod q) (α : Fin s → ZMod q)
      (β γ : Fin s → Fin p → ZMod q) (c : S) :
      (if D (fun i => if (i : ℕ) = k then gpow g x else gpow g (α i))
          (fun i j => if (i : ℕ) = k then gpow g (b j) else gpow g (β i j))
          (fun i j => if (i : ℕ) = k then gpow g (e j)
            else if (i : ℕ) < k then gpow g (γ i j) else gpow g (α i * β i j)) c
        then (1 : ℝ) else 0) =
        Ψ (Function.update α k' x) (Function.update β k' b) (Function.update γ k' e) c := by
    have hU : (fun i : Fin s => if (i : ℕ) = k then gpow g x else gpow g (α i)) =
        fun i => gpow g (Function.update α k' x i) := by
      funext i
      by_cases hi : i = k'
      · subst hi; simp [hkk]
      · simp [(hk' i).not.2 hi, Function.update_of_ne hi]
    have hV : (fun (i : Fin s) (j : Fin p) =>
        if (i : ℕ) = k then gpow g (b j) else gpow g (β i j)) =
        fun i j => gpow g (Function.update β k' b i j) := by
      funext i j
      by_cases hi : i = k'
      · subst hi; simp [hkk]
      · simp [(hk' i).not.2 hi, Function.update_of_ne hi]
    have hW : (fun (i : Fin s) (j : Fin p) => if (i : ℕ) = k then gpow g (e j)
        else if (i : ℕ) < k then gpow g (γ i j) else gpow g (α i * β i j)) =
        fun (i : Fin s) (j : Fin p) => if (i : ℕ) < k + 1 then gpow g (Function.update γ k' e i j)
          else gpow g (Function.update α k' x i * Function.update β k' b i j) := by
      funext i j
      by_cases hi : i = k'
      · subst hi; simp [hkk]
      · have hik : (i : ℕ) ≠ k := (hk' i).not.2 hi
        simp only [hik, ite_false, Function.update_of_ne hi]
        by_cases hlt : (i : ℕ) < k
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · have : ¬ (i : ℕ) < k + 1 := by omega
          simp [hlt, this]
    simp only [Ψ, hU, hV, hW]
  have hKavg : (𝔼 x : ZMod q, K x) = hybrid q g D (k + 1) := by
    have hsplit (x : ZMod q) : K x = 𝔼 b : Fin p → ZMod q, 𝔼 e : Fin p → ZMod q,
        F x fun j => (gpow g (b j), gpow g (e j)) := by
      rw [← Finset.expect_product' univ univ fun (b e : Fin p → ZMod q) =>
        F x fun j => (gpow g (b j), gpow g (e j)), Finset.univ_product_univ]
      exact Fintype.expect_equiv (Equiv.arrowProdEquivProdArrow (Fin p) (fun _ => ZMod q)
        (fun _ => ZMod q)) _ _ fun _ => rfl
    simp only [hsplit, F, hpt]
    exact expect_reparam₃ k' Ψ
  calc _ = |𝔼 x : ZMod q, 𝔼 y : ZMod q, 𝔼 z : ZMod q,
        ((𝔼 στ : Fin p → ZMod q × ZMod q, F x fun j =>
          (gpow g (στ j).1 * gpow (gpow g y) (στ j).2,
            gpow (gpow g x) (στ j).1 * gpow (gpow g z) (στ j).2)) - K x)| := by
        rw [← hKavg]
        simp only [Finset.expect_sub_distrib, Fintype.expect_const]
        rfl
    _ ≤ 𝔼 x : ZMod q, 𝔼 y : ZMod q, 𝔼 z : ZMod q,
        |(𝔼 στ : Fin p → ZMod q × ZMod q, F x fun j =>
          (gpow g (στ j).1 * gpow (gpow g y) (στ j).2,
            gpow (gpow g x) (στ j).1 * gpow (gpow g z) (στ j).2)) - K x| :=
        (abs_expect_le _ _).trans (expect_le_expect fun x _ => (abs_expect_le _ _).trans
          (expect_le_expect fun y _ => abs_expect_le _ _))
    _ ≤ 𝔼 x : ZMod q, 𝔼 y : ZMod q, 𝔼 z : ZMod q,
        if z = x * y then 1 else 0 :=
        expect_le_expect fun x _ => expect_le_expect fun y _ => expect_le_expect fun z _ =>
          hbound x y z
    _ = 1 / q := by
        simp only [Fintype.expect_ite_eq', ZMod.card, NNRat.smul_def, NNRat.cast_inv,
          NNRat.cast_natCast, mul_one, one_div, Fintype.expect_const]

omit [Fintype G] in
-- The success probabilities of the reduction in the two DDH experiments, averaged over the
-- hybrid index.
private theorem winProb_ddhReal_ddhOfMultiDDH
    (D : (Fin s → G) → (Fin s → Fin p → G) → (Fin s → Fin p → G) → S → Bool) :
    winProb (ElGamal.ddhReal q g (ddhOfMultiDDH q g D)) =
      𝔼 k : Fin (max s 1), 𝔼 x : ZMod q, 𝔼 y : ZMod q,
        𝔼 στ : Fin p → ZMod q × ZMod q, 𝔼 α : Fin s → ZMod q,
          𝔼 β : Fin s → Fin p → ZMod q, 𝔼 γ : Fin s → Fin p → ZMod q,
            𝔼 c : S,
              if ddhOfMultiDDH q g D (gpow g x) (gpow g y) (gpow g (x * y)) (k, στ, α, β, γ, c)
              then 1 else 0 := by
  rw [ElGamal.ddhReal, winProb_map_uniformOfFintype]
  simp only [← Finset.univ_product_univ, Finset.expect_product]
  exact expect_swap₃ _

omit [Fintype G] in
private theorem winProb_ddhRand_ddhOfMultiDDH
    (D : (Fin s → G) → (Fin s → Fin p → G) → (Fin s → Fin p → G) → S → Bool) :
    winProb (ElGamal.ddhRand q g (ddhOfMultiDDH q g D)) =
      𝔼 k : Fin (max s 1), 𝔼 x : ZMod q, 𝔼 y : ZMod q,
        𝔼 z : ZMod q, 𝔼 στ : Fin p → ZMod q × ZMod q,
          𝔼 α : Fin s → ZMod q, 𝔼 β : Fin s → Fin p → ZMod q,
            𝔼 γ : Fin s → Fin p → ZMod q, 𝔼 c : S,
              if ddhOfMultiDDH q g D (gpow g x) (gpow g y) (gpow g z) (k, στ, α, β, γ, c)
              then 1 else 0 := by
  rw [ElGamal.ddhRand, winProb_map_uniformOfFintype]
  simp only [← Finset.univ_product_univ, Finset.expect_product]
  exact expect_swap₄ _

-- The telescoping step of the hybrid argument with a uniform hybrid index.
private theorem abs_telescope_le {s : ℕ} (hs : 0 < s) (h : ℕ → ℝ) (Q : Fin (max s 1) → ℝ)
    {ε : ℝ} (hQ : ∀ k : Fin (max s 1), |Q k - h (k + 1)| ≤ ε) :
    |(h 0 - h s) - s * ((𝔼 k : Fin (max s 1), h k) - 𝔼 k, Q k)| ≤ s * ε := by
  have hmax : max s 1 = s := max_eq_left hs
  have hcardk : (Fintype.card (Fin (max s 1)) : ℝ) = s := by simp [hmax]
  have e1 : (s : ℝ) * ((𝔼 k : Fin (max s 1), h k) - 𝔼 k, Q k) =
      ∑ k : Fin (max s 1), (h k - Q k) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hcardk, ← sub_div,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hs.ne'),
      Finset.sum_sub_distrib]
  have e2 : ∑ k : Fin (max s 1), (h k - h (k + 1)) = h 0 - h s := by
    rw [Fin.sum_univ_eq_sum_range (fun i => h i - h (i + 1)), Finset.sum_range_sub', hmax]
  have e3 : (h 0 - h s) - s * ((𝔼 k : Fin (max s 1), h k) - 𝔼 k, Q k) =
      ∑ k : Fin (max s 1), (Q k - h (k + 1)) := by
    rw [e1, ← e2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e3]
  calc |∑ k : Fin (max s 1), (Q k - h (k + 1))| ≤ ∑ _k : Fin (max s 1), ε :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hQ k)
    _ = s * ε := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardk]

-- The hybrid argument, in signed form: the multi-DDH difference is `s` times the DDH difference
-- of the reduction, up to `s / q`.
private theorem abs_sub_sub_mul_le (hgen : ∀ x : G, x ∈ Subgroup.zpowers g)
    (hcard : Fintype.card G = q)
    (D : (Fin s → G) → (Fin s → Fin p → G) → (Fin s → Fin p → G) → S → Bool) :
    |(winProb (multiDDHReal q g D) - winProb (multiDDHRand q g D)) -
      s * (winProb (ElGamal.ddhReal q g (ddhOfMultiDDH q g D)) -
        winProb (ElGamal.ddhRand q g (ddhOfMultiDDH q g D)))| ≤ s / q := by
  rw [winProb_multiDDHReal, winProb_multiDDHRand]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  have hmax : max s 1 = s := max_eq_left hs
  have hR : winProb (ElGamal.ddhReal q g (ddhOfMultiDDH q g D)) =
      𝔼 k : Fin (max s 1), hybrid q g D k := by
    rw [winProb_ddhReal_ddhOfMultiDDH]
    exact congrArg Finset.univ.expect (funext fun k =>
      expect_real_eq_hybrid hgen hcard D k (k.is_lt.trans_eq hmax))
  rw [hR, winProb_ddhRand_ddhOfMultiDDH, ← mul_one_div (s : ℝ)]
  exact abs_telescope_le hs (hybrid q g D) _ fun k =>
    abs_expect_rand_sub_hybrid_le hgen hcard D k (k.is_lt.trans_eq hmax)

-- The bound in each group: the multi-DDH advantage is at most `s` times the DDH advantage of
-- the reduction, plus `s / q`.
theorem multiDDHAdvantage_le (hgen : ∀ x : G, x ∈ Subgroup.zpowers g)
    (hcard : Fintype.card G = q)
    (D : (Fin s → G) → (Fin s → Fin p → G) → (Fin s → Fin p → G) → S → Bool) :
    multiDDHAdvantage q g D ≤ s * ElGamal.ddhAdvantage q g (ddhOfMultiDDH q g D) + s / q := by
  have h := abs_sub_sub_mul_le hgen hcard D
  have hadd := abs_add_le ((winProb (multiDDHReal q g D) - winProb (multiDDHRand q g D)) -
      s * (winProb (ElGamal.ddhReal q g (ddhOfMultiDDH q g D)) -
        winProb (ElGamal.ddhRand q g (ddhOfMultiDDH q g D))))
    (s * (winProb (ElGamal.ddhReal q g (ddhOfMultiDDH q g D)) -
        winProb (ElGamal.ddhRand q g (ddhOfMultiDDH q g D))))
  rw [sub_add_cancel, abs_mul, Nat.abs_cast] at hadd
  rw [multiDDHAdvantage, ElGamal.ddhAdvantage]
  exact hadd.trans (by unfold winProb at h ⊢; linarith)

end Reduction

/-! ### Families of groups -/

section Asymptotic

-- Averaging a signed bound over a distribution of parameters.
private theorem abs_bind_sub_sub_mul_le {α : Type*} (μ : PMF α) (F₁ F₂ F₃ F₄ : α → PMF Bool)
    {c ε : ℝ} (h : ∀ a ∈ μ.support,
      |(winProb (F₁ a) - winProb (F₂ a)) - c * (winProb (F₃ a) - winProb (F₄ a))| ≤ ε) :
    |(winProb (μ.bind F₁) - winProb (μ.bind F₂)) -
      c * (winProb (μ.bind F₃) - winProb (μ.bind F₄))| ≤ ε := by
  have hμ : Summable fun a => (μ a).toReal := ENNReal.summable_toReal (by simp [μ.tsum_coe])
  have hone : ∑' a, (μ a).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun a => μ.apply_ne_top a, μ.tsum_coe, ENNReal.toReal_one]
  have hs (K : α → PMF Bool) : Summable fun a => (μ a).toReal * winProb (K a) :=
    hμ.of_nonneg_of_le (fun a => mul_nonneg ENNReal.toReal_nonneg (winProb_nonneg _))
      (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg (winProb_le_one _))
  let t : α → ℝ := fun a =>
    (winProb (F₁ a) - winProb (F₂ a)) - c * (winProb (F₃ a) - winProb (F₄ a))
  have hsum' := ((hs F₁).sub (hs F₂)).sub (((hs F₃).sub (hs F₄)).mul_left c)
  have hsum : Summable fun a => (μ a).toReal * t a :=
    hsum'.congr fun a => by simp only [t]; ring
  have heq : (winProb (μ.bind F₁) - winProb (μ.bind F₂)) -
      c * (winProb (μ.bind F₃) - winProb (μ.bind F₄)) = ∑' a, (μ a).toReal * t a := by
    rw [winProb_bind, winProb_bind, winProb_bind, winProb_bind, ← (hs F₁).tsum_sub (hs F₂),
      ← (hs F₃).tsum_sub (hs F₄), ← tsum_mul_left,
      ← ((hs F₁).sub (hs F₂)).tsum_sub (((hs F₃).sub (hs F₄)).mul_left c)]
    exact tsum_congr fun a => by simp only [t]; ring
  have hle (a : α) : (μ a).toReal * t a ≤ (μ a).toReal * ε ∧
      -((μ a).toReal * ε) ≤ (μ a).toReal * t a := by
    by_cases ha : a ∈ μ.support
    · have h' := abs_le.1 (h a ha)
      have hμa : 0 ≤ (μ a).toReal := ENNReal.toReal_nonneg
      exact ⟨mul_le_mul_of_nonneg_left h'.2 hμa, by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left h'.1 hμa⟩
    · rw [PMF.mem_support_iff, not_not] at ha
      simp [ha]
  have hε : ∑' a, (μ a).toReal * ε = ε := by rw [tsum_mul_right, hone, one_mul]
  rw [heq]
  refine abs_le.2 ⟨?_, ?_⟩
  · have h1 := Summable.tsum_le_tsum (fun a => (hle a).2) (hμ.mul_right ε).neg hsum
    rwa [tsum_neg, hε] at h1
  · have h2 := Summable.tsum_le_tsum (fun a => (hle a).1) hsum (hμ.mul_right ε)
    rwa [hε] at h2

variable {D : ℕ → Type*} {G : (n : ℕ) → D n → Type*} [∀ n d, CommGroup (G n d)]
  [∀ n d, Fintype (G n d)] {q : (n : ℕ) → D n → ℕ} [∀ n d, NeZero (q n d)] {S : ℕ → Type*}
  [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)] (setup : (n : ℕ) → PMF (D n))
  (g : (n : ℕ) → (d : D n) → G n d) (s p : ℕ → ℕ)

-- Under DDH for the distinguishers made from multi-DDH distinguishers, every admissible family
-- of multi-DDH distinguishers has negligible advantage.
private theorem multiDDH_asymptoticallySecure
    (hgroup : ∀ n, ∀ d ∈ (setup n).support, (q n d).Prime ∧ Fintype.card (G n d) = q n d ∧
      ∀ x : G n d, x ∈ Subgroup.zpowers (g n d))
    (hs : ∃ e N : ℕ, ∀ n, N ≤ n → s n ≤ n ^ e) (b : ℕ → ℝ) (hb : NegligibleAdv b)
    (hq : ∀ n, ∀ d ∈ (setup n).support, (1 : ℝ) / q n d ≤ b n)
    (AdmA : ((n : ℕ) → (d : D n) → (Fin (s n) → G n d) → (Fin (s n) → Fin (p n) → G n d) →
      (Fin (s n) → Fin (p n) → G n d) → S n → Bool) → Prop)
    (AdmB : ((n : ℕ) → (d : D n) → G n d → G n d → G n d →
      Fin (max (s n) 1) × (Fin (p n) → ZMod (q n d) × ZMod (q n d)) × (Fin (s n) → ZMod (q n d)) ×
        (Fin (s n) → Fin (p n) → ZMod (q n d)) × (Fin (s n) → Fin (p n) → ZMod (q n d)) × S n →
          Bool) → Prop)
    (hred : ∀ A, AdmA A → AdmB fun n d => ddhOfMultiDDH (q n d) (g n d) (A n d))
    (hDDH : AsymptoticallySecure
      (fun n (B : (d : D n) → G n d → G n d → G n d →
        Fin (max (s n) 1) × (Fin (p n) → ZMod (q n d) × ZMod (q n d)) ×
          (Fin (s n) → ZMod (q n d)) × (Fin (s n) → Fin (p n) → ZMod (q n d)) ×
            (Fin (s n) → Fin (p n) → ZMod (q n d)) × S n → Bool) =>
        advantage ((setup n).bind fun d => ElGamal.ddhReal (q n d) (g n d) (B d))
          ((setup n).bind fun d => ElGamal.ddhRand (q n d) (g n d) (B d))) AdmB) :
    AsymptoticallySecure
      (fun n (A : (d : D n) → (Fin (s n) → G n d) → (Fin (s n) → Fin (p n) → G n d) →
        (Fin (s n) → Fin (p n) → G n d) → S n → Bool) =>
        advantage ((setup n).bind fun d => multiDDHReal (q n d) (g n d) (A d))
          ((setup n).bind fun d => multiDDHRand (q n d) (g n d) (A d))) AdmA := by
  intro A hA
  obtain ⟨e, N, hsN⟩ := hs
  have hpoly : ∃ N : ℕ, ∀ n, N ≤ n → 0 ≤ (s n : ℝ) ∧ (s n : ℝ) ≤ (n : ℝ) ^ e :=
    ⟨N, fun n hn => ⟨Nat.cast_nonneg _, by exact_mod_cast hsN n hn⟩⟩
  refine (((hDDH _ (hred A hA)).mul_of_poly_bound hpoly).add
    (hb.mul_of_poly_bound hpoly)).mono fun n => ?_
  have hsig := abs_bind_sub_sub_mul_le (setup n)
    (fun d => multiDDHReal (q n d) (g n d) (A n d)) (fun d => multiDDHRand (q n d) (g n d) (A n d))
    (fun d => ElGamal.ddhReal (q n d) (g n d) (ddhOfMultiDDH (q n d) (g n d) (A n d)))
    (fun d => ElGamal.ddhRand (q n d) (g n d) (ddhOfMultiDDH (q n d) (g n d) (A n d)))
    (c := s n) (ε := s n * b n) fun d hd => by
      have : Fact (q n d).Prime := ⟨(hgroup n d hd).1⟩
      refine (abs_sub_sub_mul_le (hgroup n d hd).2.2 (hgroup n d hd).2.1 (A n d)).trans ?_
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (hq n d hd) (Nat.cast_nonneg _)
  have hadd := abs_add_le
    ((winProb ((setup n).bind fun d => multiDDHReal (q n d) (g n d) (A n d)) -
      winProb ((setup n).bind fun d => multiDDHRand (q n d) (g n d) (A n d))) -
      s n * (winProb ((setup n).bind fun d =>
          ElGamal.ddhReal (q n d) (g n d) (ddhOfMultiDDH (q n d) (g n d) (A n d))) -
        winProb ((setup n).bind fun d =>
          ElGamal.ddhRand (q n d) (g n d) (ddhOfMultiDDH (q n d) (g n d) (A n d)))))
    (s n * (winProb ((setup n).bind fun d =>
          ElGamal.ddhReal (q n d) (g n d) (ddhOfMultiDDH (q n d) (g n d) (A n d))) -
        winProb ((setup n).bind fun d =>
          ElGamal.ddhRand (q n d) (g n d) (ddhOfMultiDDH (q n d) (g n d) (A n d)))))
  rw [sub_add_cancel, abs_mul, Nat.abs_cast] at hadd
  simp only [Pi.add_apply, advantage]
  linarith

variable (S) in
/-- **Multi-DDH from DDH.** For each $n \in \mathbb{N}$ let $\mathrm{setup}_n$ be a distribution on
a type $D_n$ of group descriptions; let each description $d$ give a finite commutative group
$G_{n,d}$, an element $g = g_{n,d}$ and a modulus $q = q_{n,d} \ge 1$, and for $h \in G_{n,d}$ and
$a \in \mathbb{Z}/q$ write $h^a$ for $h^{\bar a}$, where $\bar a$ is the representative of $a$ in
$\{0, \dots, q - 1\}$. Suppose that for every $n$ and every $d$ that $\mathrm{setup}_n$ can produce,
$q_{n,d}$ is prime, $G_{n,d}$ has $q_{n,d}$ elements and $g_{n,d}$ generates it. Let
$s(n), p(n) \in \mathbb{N}$ be counts and $S_n$ a finite nonempty set of coins.

A multi-DDH distinguisher $A$ maps families $u = (u_i)$, $v = (v_{ij})$ and $w = (w_{ij})$ of
elements of $G_{n,d}$, indexed by $i < s(n)$ and $j < p(n)$, and coins $c \in S_n$ to a bit. In the
real multi-DDH experiment the exponents $\alpha_i, \beta_{ij} \in \mathbb{Z}/q$ and the coins $c$
are uniform and independent, and $A$ receives $u_i = g^{\alpha_i}$, $v_{ij} = g^{\beta_{ij}}$ and
$w_{ij} = g^{\alpha_i \beta_{ij}}$; in the random multi-DDH experiment it receives
$w_{ij} = g^{\gamma_{ij}}$ instead, for further independent uniform $\gamma_{ij} \in \mathbb{Z}/q$.
The multi-DDH advantage of $A$ is the absolute difference of its probabilities of outputting true
in the two experiments. A DDH distinguisher $B$ with coins in a finite nonempty set $R$ maps
$X, Y, Z \in G_{n,d}$ and $r \in R$ to a bit; in the real DDH experiment $x, y \in \mathbb{Z}/q$ and
$r$ are uniform and independent and $B$ receives $(g^x, g^y, g^{xy})$, in the random DDH experiment
it receives $(g^x, g^y, g^z)$ for a further uniform $z \in \mathbb{Z}/q$, and the DDH advantage of
$B$ is the absolute difference of its probabilities of outputting true in the two.

The DDH distinguisher $B(A)$ made from $A$ has coins
$(k, (\sigma_j, \tau_j)_j, \alpha, \beta, \gamma, c)$, with $k < \max(s(n), 1)$,
$\sigma_j, \tau_j \in \mathbb{Z}/q$ for $j < p(n)$, exponents
$\alpha_i, \beta_{ij}, \gamma_{ij} \in \mathbb{Z}/q$ and $c \in S_n$. On $(X, Y, Z)$ it outputs
$A(u, v, w, c)$, where row $k$ is $u_k = X$, $v_{kj} = g^{\sigma_j} Y^{\tau_j}$ and
$w_{kj} = X^{\sigma_j} Z^{\tau_j}$, a row $i < k$ is $u_i = g^{\alpha_i}$, $v_{ij} = g^{\beta_{ij}}$
and $w_{ij} = g^{\gamma_{ij}}$, and a row $i > k$ is $u_i = g^{\alpha_i}$, $v_{ij} = g^{\beta_{ij}}$
and $w_{ij} = g^{\alpha_i \beta_{ij}}$. Then:

1. for all $n$, every $d$ that $\mathrm{setup}_n$ can produce and every multi-DDH distinguisher $A$,
   the multi-DDH advantage of $A$ is at most $s(n)$ times the DDH advantage of $B(A)$, plus
   $s(n)/q_{n,d}$; for $s(n) = 0$ this says that the multi-DDH advantage of $A$ is $0$;
2. suppose that $s(n) \le n^e$ for some $e \in \mathbb{N}$ and all large $n$, as for a polynomial
   count, and that $1/q_{n,d} \le b(n)$ for a negligible function $b$, every $n$ and every $d$ that
   $\mathrm{setup}_n$ can produce. Take any class of admissible families $(A_n)_n$ of multi-DDH
   distinguishers, where $A_n$ may depend on $d$, and any class of admissible families of DDH
   distinguishers with the coins of $B(A_n)$, which may depend on $d$ too, such that the
   distinguishers $B(A_n)$ made from an admissible family form an admissible family. If every
   admissible family of DDH distinguishers has negligible advantage, with $d$ drawn from
   $\mathrm{setup}_n$ in both DDH experiments (the DDH assumption), then every admissible family of
   multi-DDH distinguishers has negligible advantage, with $d$ drawn from $\mathrm{setup}_n$ in both
   multi-DDH experiments: the two distributions are computationally indistinguishable. A function
   of $n$ is negligible when for every $c$ it is at most $1/n^c$ for all large $n$.

Source: derived here, for the distributions $D$ and $R$ of [D. Boneh and V. Shoup, *A Graduate
Course in Applied Cryptography* (Exercise 10.11, p. 426)][boneh2023graduate], following the hybrid
argument suggested in [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*
(Exercise 10.12, p. 427)][boneh2023graduate]. -/
theorem multiDDH_hard_of_ddh
    (hgroup : ∀ n, ∀ d ∈ (setup n).support, (q n d).Prime ∧ Fintype.card (G n d) = q n d ∧
      ∀ x : G n d, x ∈ Subgroup.zpowers (g n d)) :
    (∀ n, ∀ d ∈ (setup n).support, ∀ A : (Fin (s n) → G n d) → (Fin (s n) → Fin (p n) → G n d) →
        (Fin (s n) → Fin (p n) → G n d) → S n → Bool,
      multiDDHAdvantage (q n d) (g n d) A ≤
        s n * ElGamal.ddhAdvantage (q n d) (g n d) (ddhOfMultiDDH (q n d) (g n d) A) +
          s n / q n d) ∧
    ((∃ e N : ℕ, ∀ n, N ≤ n → s n ≤ n ^ e) → ∀ b : ℕ → ℝ, NegligibleAdv b →
      (∀ n, ∀ d ∈ (setup n).support, (1 : ℝ) / q n d ≤ b n) →
      ∀ (AdmA : ((n : ℕ) → (d : D n) → (Fin (s n) → G n d) →
          (Fin (s n) → Fin (p n) → G n d) → (Fin (s n) → Fin (p n) → G n d) → S n → Bool) → Prop)
        (AdmB : ((n : ℕ) → (d : D n) → G n d → G n d → G n d →
          Fin (max (s n) 1) × (Fin (p n) → ZMod (q n d) × ZMod (q n d)) ×
            (Fin (s n) → ZMod (q n d)) × (Fin (s n) → Fin (p n) → ZMod (q n d)) ×
              (Fin (s n) → Fin (p n) → ZMod (q n d)) × S n → Bool) → Prop),
        (∀ A, AdmA A → AdmB fun n d => ddhOfMultiDDH (q n d) (g n d) (A n d)) →
        AsymptoticallySecure
          (fun n (B : (d : D n) → G n d → G n d → G n d →
            Fin (max (s n) 1) × (Fin (p n) → ZMod (q n d) × ZMod (q n d)) ×
              (Fin (s n) → ZMod (q n d)) × (Fin (s n) → Fin (p n) → ZMod (q n d)) ×
                (Fin (s n) → Fin (p n) → ZMod (q n d)) × S n → Bool) =>
            advantage ((setup n).bind fun d => ElGamal.ddhReal (q n d) (g n d) (B d))
              ((setup n).bind fun d => ElGamal.ddhRand (q n d) (g n d) (B d))) AdmB →
        AsymptoticallySecure
          (fun n (A : (d : D n) → (Fin (s n) → G n d) → (Fin (s n) → Fin (p n) → G n d) →
            (Fin (s n) → Fin (p n) → G n d) → S n → Bool) =>
            advantage ((setup n).bind fun d => multiDDHReal (q n d) (g n d) (A d))
              ((setup n).bind fun d => multiDDHRand (q n d) (g n d) (A d))) AdmA) :=
  ⟨fun n d hd A => by
    have : Fact (q n d).Prime := ⟨(hgroup n d hd).1⟩
    exact multiDDHAdvantage_le (hgroup n d hd).2.2 (hgroup n d hd).2.1 A,
    fun hs b hb hq AdmA AdmB hred hDDH =>
      multiDDH_asymptoticallySecure setup g s p hgroup hs b hb hq AdmA AdmB hred hDDH⟩

end Asymptotic

end Cslib.Crypto.PublicKey.MultiDDH
