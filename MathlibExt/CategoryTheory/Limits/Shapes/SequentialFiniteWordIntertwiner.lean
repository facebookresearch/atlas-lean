/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPositivePeriodModelNaturality
public meta import Mathlib.Tactic

/-!
# Native finite-word kernel and limit intertwiner transport

Actual endpoint maps intertwining the original endomorphisms and finite word
maps give a map of the original finite-word towers and their chosen categorical
kernels. The earned limit-kernel isomorphisms commute with those actual maps.

For endpoint isomorphisms, the native kernel-map isomorphism and the earned
models give an actual chosen-limit isomorphism. Its forward map is exactly the
original finite-tower limit map, not an assumed model-comparison field.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral

variable {R : Type uR} [Ring R]

/-- **Actual finite-word tower intertwiner.**
Let \(R\) be a ring and \(M,N,M\prime,N\prime\) modules in one carrier universe. Take \(t:M\to
M\), \(t\prime:M\prime\to M\prime\), \(d>0\), and \(w_i:N\to M,w_i\prime:N\prime\to M\prime\)
for \(i:\mathrm{Fin}(d)\). The actual maps \(a:M\to M\prime,b:N\to N\prime\) satisfy \(a
t=t\prime a\) and \(a w_i=w_i\prime b\). Write \(P(a,b)(m,c)=(a(m),b(c))\) and \(B,B\prime\) for
their original cyclic triangular towers.

\[
B\xrightarrow{\;P(a,b)\;}B\prime,\qquad (m,c)\longmapsto(a(m),b(c)).
\]

Source: derived here. -/
def finiteTowerMap {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ i, w i ≫ a = b ≫ w' i) :
    finiteTower M N t d hd w ⟶ finiteTower M' N' t' d hd w' :=
  towerMap t t' (cyclicWord hd w) (cyclicWord hd w') a b ht
    (fun n => hw ⟨n % d, Nat.mod_lt n hd⟩)

/-- **The original finite-relation square.**
Let \(R\) be a ring and \(M,N,M\prime,N\prime\) modules in one carrier universe. Take \(t:M\to
M\), \(t\prime:M\prime\to M\prime\), \(d>0\), and \(w_i:N\to M,w_i\prime:N\prime\to M\prime\)
for \(i:\mathrm{Fin}(d)\). The actual maps \(a:M\to M\prime,b:N\to N\prime\) satisfy \(a
t=t\prime a\) and \(a w_i=w_i\prime b\). Write \(P(a,b)(m,c)=(a(m),b(c))\) and \(B,B\prime\) for
their original cyclic triangular towers. Write \(\rho(m,c)=(1-t^d)m-\sum_{i<d}t^i w_i(c)\), and
\(\rho\prime\) for the target relation.

\[
\rho\prime\circ P(a,b)=a\circ\rho.
\]

Source: derived here. -/
theorem finiteRelation_naturality {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ i, w i ≫ a = b ≫ w' i) :
    PeriodTwo.pairMap a b ≫ finiteRelation M' N' t' d w' =
      finiteRelation M N t d w ≫ a := by
  simpa only [relation_cyclic] using relation_naturality t t'
    (cyclicWord hd w) (cyclicWord hd w') a b ht
    (fun n => hw ⟨n % d, Nat.mod_lt n hd⟩) d

/-- **Actual chosen-kernel intertwiner.**
Let \(R\) be a ring and \(M,N,M\prime,N\prime\) modules in one carrier universe. Take \(t:M\to
M\), \(t\prime:M\prime\to M\prime\), \(d>0\), and \(w_i:N\to M,w_i\prime:N\prime\to M\prime\)
for \(i:\mathrm{Fin}(d)\). The actual maps \(a:M\to M\prime,b:N\to N\prime\) satisfy \(a
t=t\prime a\) and \(a w_i=w_i\prime b\). Write \(P(a,b)(m,c)=(a(m),b(c))\) and \(B,B\prime\) for
their original cyclic triangular towers. Write \(\rho(m,c)=(1-t^d)m-\sum_{i<d}t^i w_i(c)\), and
\(\rho\prime\) for the target relation.

\[
K(a,b):\ker\rho\longrightarrow\ker\rho\prime.
\]

Source: derived here. -/
def finiteKernelMap {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ i, w i ≫ a = b ≫ w' i) :
    kernel (finiteRelation M N t d w) ⟶ kernel (finiteRelation M' N' t' d w') :=
  kernel.map _ _ (PeriodTwo.pairMap a b) a
    (finiteRelation_naturality t t' d hd w w' a b ht hw).symm

/-- **Native kernel inclusion readout.**
Let \(R\) be a ring and \(M,N,M\prime,N\prime\) modules in one carrier universe. Take \(t:M\to
M\), \(t\prime:M\prime\to M\prime\), \(d>0\), and \(w_i:N\to M,w_i\prime:N\prime\to M\prime\)
for \(i:\mathrm{Fin}(d)\). The actual maps \(a:M\to M\prime,b:N\to N\prime\) satisfy \(a
t=t\prime a\) and \(a w_i=w_i\prime b\). Write \(P(a,b)(m,c)=(a(m),b(c))\) and \(B,B\prime\) for
their original cyclic triangular towers. Write \(\rho(m,c)=(1-t^d)m-\sum_{i<d}t^i w_i(c)\), and
\(\rho\prime\) for the target relation. Let \(\iota,\iota\prime\) be the native kernel
inclusions and \(K(a,b)\) the induced native kernel map.

\[
\iota\prime\circ K(a,b)=P(a,b)\circ\iota.
\]

Source: derived here. -/
@[reassoc]
theorem finiteKernelMap_ι {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ i, w i ≫ a = b ≫ w' i) :
    finiteKernelMap t t' d hd w w' a b ht hw ≫ kernel.ι (finiteRelation M' N' t' d w') =
      kernel.ι (finiteRelation M N t d w) ≫ PeriodTwo.pairMap a b :=
  kernel.lift_ι _ _ _

/-- **Naturality of the actual finite-word limit-kernel isomorphism.**
Let \(R\) be a ring and \(M,N,M\prime,N\prime\) modules in one carrier universe. Take \(t:M\to
M\), \(t\prime:M\prime\to M\prime\), \(d>0\), and \(w_i:N\to M,w_i\prime:N\prime\to M\prime\)
for \(i:\mathrm{Fin}(d)\). The actual maps \(a:M\to M\prime,b:N\to N\prime\) satisfy \(a
t=t\prime a\) and \(a w_i=w_i\prime b\). Write \(P(a,b)(m,c)=(a(m),b(c))\) and \(B,B\prime\) for
their original cyclic triangular towers. Write \(\rho(m,c)=(1-t^d)m-\sum_{i<d}t^i w_i(c)\), and
\(\rho\prime\) for the target relation. The actual homogeneous left limits for \(t,t\prime\) are
zero. Let \(H:\lim B\cong\ker\rho\) and \(H\prime:\lim B\prime\cong\ker\rho\prime\) denote the
constructed native models.

\[
H\prime\circ\lim P(a,b)=K(a,b)\circ H.
\]

Source: derived here. -/
theorem finiteLimitKernelIso_naturality {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ i, w i ≫ a = b ≫ w' i)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t)))
    (hleft' : IsZero (limit (PeriodTwo.leftTower M' t'))) :
    limMap (finiteTowerMap t t' d hd w w' a b ht hw) ≫
      (finiteLimitNativeKernelIso M' N' t' d hd w' hleft').hom =
    (finiteLimitNativeKernelIso M N t d hd w hleft).hom ≫
      finiteKernelMap t t' d hd w w' a b ht hw := by
  apply (cancel_mono (kernel.ι (finiteRelation M' N' t' d w'))).mp
  calc
    (limMap (finiteTowerMap t t' d hd w w' a b ht hw) ≫
        (finiteLimitNativeKernelIso M' N' t' d hd w' hleft').hom) ≫
        kernel.ι (finiteRelation M' N' t' d w') =
      limMap (finiteTowerMap t t' d hd w w' a b ht hw) ≫
        limit.π (finiteTower M' N' t' d hd w') (op 0) := by
          rw [Category.assoc, finiteLimitNativeKernelIso_hom_ι]
    _ = limit.π (finiteTower M N t d hd w) (op 0) ≫ PeriodTwo.pairMap a b :=
      limit.map_π (finiteTowerMap t t' d hd w w' a b ht hw) (op 0)
    _ = ((finiteLimitNativeKernelIso M N t d hd w hleft).hom ≫
          kernel.ι (finiteRelation M N t d w)) ≫ PeriodTwo.pairMap a b := by
            rw [finiteLimitNativeKernelIso_hom_ι]
    _ = ((finiteLimitNativeKernelIso M N t d hd w hleft).hom ≫
          finiteKernelMap t t' d hd w w' a b ht hw) ≫
          kernel.ι (finiteRelation M' N' t' d w') := by
            rw [Category.assoc, finiteKernelMap_ι, ← Category.assoc]

/-- **Naturality of the actual inverse finite-kernel model.**
Let \(R\) be a ring and \(M,N,M\prime,N\prime\) modules in one carrier universe. Take \(t:M\to
M\), \(t\prime:M\prime\to M\prime\), \(d>0\), and \(w_i:N\to M,w_i\prime:N\prime\to M\prime\)
for \(i:\mathrm{Fin}(d)\). The actual maps \(a:M\to M\prime,b:N\to N\prime\) satisfy \(a
t=t\prime a\) and \(a w_i=w_i\prime b\). Write \(P(a,b)(m,c)=(a(m),b(c))\) and \(B,B\prime\) for
their original cyclic triangular towers. Write \(\rho(m,c)=(1-t^d)m-\sum_{i<d}t^i w_i(c)\), and
\(\rho\prime\) for the target relation. The actual homogeneous left limits for \(t,t\prime\) are
zero. Let \(H:\lim B\cong\ker\rho\) and \(H\prime:\lim B\prime\cong\ker\rho\prime\) denote the
constructed native models.

\[
(H\prime)^{-1}\circ K(a,b)=\lim P(a,b)\circ H^{-1}.
\]

Source: derived here. -/
theorem finiteLimitKernelIso_inv_naturality {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (a : M ⟶ M') (b : N ⟶ N') (ht : t ≫ a = a ≫ t')
    (hw : ∀ i, w i ≫ a = b ≫ w' i)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t)))
    (hleft' : IsZero (limit (PeriodTwo.leftTower M' t'))) :
    finiteKernelMap t t' d hd w w' a b ht hw ≫
      (finiteLimitNativeKernelIso M' N' t' d hd w' hleft').inv =
    (finiteLimitNativeKernelIso M N t d hd w hleft).inv ≫
      limMap (finiteTowerMap t t' d hd w w' a b ht hw) := by
  apply (cancel_epi (finiteLimitNativeKernelIso M N t d hd w hleft).hom).mp
  rw [← Category.assoc, ← finiteLimitKernelIso_naturality, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- **Actual pair isomorphism from endpoint isomorphisms.**
Let \(R\) be a ring, let \(M,N,M\prime,N\prime\) be modules in one carrier universe, and take
actual module isomorphisms \(a:M\cong M\prime,b:N\cong N\prime\).

\[
M\times N\cong M\prime\times N\prime,\qquad(m,c)\longmapsto(a(m),b(c)).
\]

Source: derived here. -/
def endpointPairIso {M N M' N' : ModuleCat.{vM} R} (a : M ≅ M') (b : N ≅ N') :
    PeriodTwo.middle M N ≅ PeriodTwo.middle M' N' where
  hom := PeriodTwo.pairMap a.hom b.hom
  inv := PeriodTwo.pairMap a.inv b.inv
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · exact congrArg (fun f : M ⟶ M => f.hom z.1) a.hom_inv_id
    · exact congrArg (fun f : N ⟶ N => f.hom z.2) b.hom_inv_id
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · exact congrArg (fun f : M' ⟶ M' => f.hom z.1) a.inv_hom_id
    · exact congrArg (fun f : N' ⟶ N' => f.hom z.2) b.inv_hom_id

/-- **Native chosen-kernel isomorphism for actual endpoint intertwiners.**
Let \(R\) be a ring and \(M,N,M\prime,N\prime\) modules in one carrier universe. Take \(t:M\to
M\), \(t\prime:M\prime\to M\prime\), \(d>0\), and \(w_i:N\to M,w_i\prime:N\prime\to M\prime\)
for \(i:\mathrm{Fin}(d)\). Here \(a:M\cong M\prime,b:N\cong N\prime\) are actual endpoint
isomorphisms; their forward maps satisfy \(a t=t\prime a\) and \(a w_i=w_i\prime b\). Write
\(\rho(m,c)=(1-t^d)m-\sum_{i<d}t^i w_i(c)\), and \(\rho\prime\) for the target relation.

\[
K(a,b):\ker\rho\cong\ker\rho\prime.
\]

Source: derived here. -/
def finiteKernelIso {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (a : M ≅ M') (b : N ≅ N') (ht : t ≫ a.hom = a.hom ≫ t')
    (hw : ∀ i, w i ≫ a.hom = b.hom ≫ w' i) :
    kernel (finiteRelation M N t d w) ≅ kernel (finiteRelation M' N' t' d w') :=
  kernel.mapIso _ _ (endpointPairIso a b) a
    (finiteRelation_naturality t t' d hd w w' a.hom b.hom ht hw).symm

/-- **Actual chosen-limit isomorphism for endpoint transport.**
Let \(R\) be a ring and \(M,N,M\prime,N\prime\) modules in one carrier universe. Take \(t:M\to
M\), \(t\prime:M\prime\to M\prime\), \(d>0\), and \(w_i:N\to M,w_i\prime:N\prime\to M\prime\)
for \(i:\mathrm{Fin}(d)\). Here \(a:M\cong M\prime,b:N\cong N\prime\) are actual endpoint
isomorphisms; their forward maps satisfy \(a t=t\prime a\) and \(a w_i=w_i\prime b\). Write
\(\rho(m,c)=(1-t^d)m-\sum_{i<d}t^i w_i(c)\), and \(\rho\prime\) for the target relation. The
actual homogeneous left limits for \(t,t\prime\) are zero. Let \(H:\lim B\cong\ker\rho\) and
\(H\prime:\lim B\prime\cong\ker\rho\prime\) denote the constructed native models.

\[
\Phi=(H\prime)^{-1}K(a,b)H:\lim B\cong\lim B\prime.
\]

Source: derived here. -/
def finiteLimitIso {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (a : M ≅ M') (b : N ≅ N') (ht : t ≫ a.hom = a.hom ≫ t')
    (hw : ∀ i, w i ≫ a.hom = b.hom ≫ w' i)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t)))
    (hleft' : IsZero (limit (PeriodTwo.leftTower M' t'))) :
    limit (finiteTower M N t d hd w) ≅ limit (finiteTower M' N' t' d hd w') :=
  finiteLimitNativeKernelIso M N t d hd w hleft ≪≫
    finiteKernelIso t t' d hd w w' a b ht hw ≪≫
      (finiteLimitNativeKernelIso M' N' t' d hd w' hleft').symm

/-- **The isomorphism's forward map is the actual finite-tower limit map.**
Let \(R\) be a ring and \(M,N,M\prime,N\prime\) modules in one carrier universe. Take \(t:M\to
M\), \(t\prime:M\prime\to M\prime\), \(d>0\), and \(w_i:N\to M,w_i\prime:N\prime\to M\prime\)
for \(i:\mathrm{Fin}(d)\). Here \(a:M\cong M\prime,b:N\cong N\prime\) are actual endpoint
isomorphisms; their forward maps satisfy \(a t=t\prime a\) and \(a w_i=w_i\prime b\). Write
\(\rho(m,c)=(1-t^d)m-\sum_{i<d}t^i w_i(c)\), and \(\rho\prime\) for the target relation. The
actual homogeneous left limits for \(t,t\prime\) are zero. Let \(H:\lim B\cong\ker\rho\) and
\(H\prime:\lim B\prime\cong\ker\rho\prime\) denote the constructed native models. Let \(\Phi\)
be the constructed chosen-limit isomorphism.

\[
\Phi.\mathrm{hom}=\lim P(a,b).
\]

Source: derived here. -/
theorem finiteLimitIso_hom {M N M' N' : ModuleCat.{vM} R}
    (t : M ⟶ M) (t' : M' ⟶ M') (d : ℕ) (hd : 0 < d)
    (w : Fin d → (N ⟶ M)) (w' : Fin d → (N' ⟶ M'))
    (a : M ≅ M') (b : N ≅ N') (ht : t ≫ a.hom = a.hom ≫ t')
    (hw : ∀ i, w i ≫ a.hom = b.hom ≫ w' i)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t)))
    (hleft' : IsZero (limit (PeriodTwo.leftTower M' t'))) :
    (finiteLimitIso t t' d hd w w' a b ht hw hleft hleft').hom =
      limMap (finiteTowerMap t t' d hd w w' a.hom b.hom ht hw) := by
  change ((finiteLimitNativeKernelIso M N t d hd w hleft).hom ≫
    finiteKernelMap t t' d hd w w' a.hom b.hom ht hw) ≫
      (finiteLimitNativeKernelIso M' N' t' d hd w' hleft').inv = _
  rw [← finiteLimitKernelIso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end CategoryTheory.Limits.PeriodicGeneral
