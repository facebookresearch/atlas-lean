# The projection formula for dualizable objects

Let F:C⇄D:G be an infinity-adjunction with F strong symmetric monoidal. If c∈C is dualizable, the natural projection map c⊗G(d)→G(F(c)⊗d) is an equivalence for every d∈D.

## Proof sketch

For x∈C, move the dual c_dual across the tensor to identify Map_C(x,c⊗Gd) with Map_C(c_dual⊗x,Gd). Adjunction and the monoidal identification F(c_dual)=F(c)_dual turn this into Map_D(Fx,Fc⊗d), hence into Map_C(x,G(Fc⊗d)). Yoneda gives the claimed equivalence, and tracking the adjunction counit identifies it with the projection map.

## Depends on

- [Adjunction of infinity-categories](../../../../higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/infinity-adjunction.md)
- [Dualizable object in a symmetric monoidal higher category](dualizable-object.md)

## Proof depends on

- [The higher Yoneda embedding is fully faithful](../../../../higher-categories/infinity-category-theory/yoneda-and-presheaves/infinity-yoneda-fully-faithful.md)

## Sources

- Bhargav Bhatt and Daniel Halpern-Leistner, Tannaka duality revisited, Advances in Mathematics 316 (2017), 576–612, DOI 10.1016/j.aim.2016.08.040 — [source edition](https://arxiv.org/pdf/1507.01925v1), Proof of Theorem 4.1: projection formula checked on compact dualizable generators.
- Benjamin Antieau and David Gepner, Brauer groups and étale cohomology in derived algebraic geometry, Geometry & Topology 18 (2014), 1149–1244, DOI 10.2140/gt.2014.18.1149 — [source edition](https://msp.org/gt/2014/18-2/gt-v18-n2-p. 14-p.pdf), §3.1, closed linear tensor framework.
