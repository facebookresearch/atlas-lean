# Extendability and fiber cohomology of the common system

Ω, C and Ω⊗C are extendable and locally cohomological systems on every K. Each fiber has cohomology Q in degree zero and zero elsewhere. The two unit inclusions Ωn→Ωn⊗Cn and Cn→Ωn⊗Cn are quasi-isomorphisms.

## Proof sketch

Use the separate extendability of Ω and C and the general tensor-system extendability theorem. Let iΩ,eΩ,hΩ and iC,eC,hC be the two specified cochain deformation retractions onto Q. On the tensor complex, Hleft(ω⊗c)=hΩ(ω)⊗c satisfies dHleft+Hleft d=(id−iΩeΩ)⊗id; Hright(ω⊗c)=(-1)^|ω| ω⊗hC(c) satisfies dHright+Hright d=id⊗(id−iCeC). Expand on a homogeneous tensor: the cross terms cancel by the degree−1 of h. These formulas require only rational cochain complexes, not commutative multiplication or a generator-pair presentation of C. They give the two unit-inclusion cohomology isomorphisms. Equivalently apply the existing general contraction of acyclic rational tensor-kernel complexes to ker(eΩ)⊗C and to the signed flip of Ω⊗ker(eC). Unit-preserving simplex maps identify the constant fiber cohomology Q.

## Depends on

- [A common system for polynomial forms and simplicial cochains](common-polynomial-cochain-system.md)

## Proof depends on

- [Extending polynomial forms from the entire boundary](../simplex-forms/polynomial-boundary-extension.md)
- [The simplex-cochain system is extendable](../cochains-and-integration/cochain-system-extendability.md)
- [Tensor products preserve extendability](tensor-system-extendability.md)
- [The polynomial Poincaré lemma on a simplex](../simplex-forms/simplex-polynomial-poincare.md)
- [Contracting the cochains of a standard simplex](../cochains-and-integration/cochain-simplex-contraction.md)
- [Tensoring a contracted rational complex](../../cylinders-and-contractible-pairs/tensor-acyclic-rational-complex.md)
- [Signed tensor products of simplex cochain systems](signed-tensor-simplex-systems.md)

## Sources

- Stephen Halperin, Lectures on minimal models, Mémoires de la SMF (N.S.) 9–10 (1983), 1–261 — [source edition](https://smf.emath.fr/system/files/filepdf/MSMF_1983_2_9-10__1_0_0.pdf), §13.11 and proof of Theorem14.18, pp175–176,185–186.
