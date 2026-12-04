# Gap diagrams are equivalent to finite flags

Let C be a small stable infinity-category. For n≥0, restrict a gap diagram A:Ar[n]→C to its first row A_(0,1)→⋯→A_(0,n). This induces an equivalence S_n C≃Fun([n−1],C), where [−1] is empty and S_0 C is the zero infinity-category. The source S_n is the full zero-diagonal cofiber-diagram category. In particular each S_n C is stable.

## Proof sketch

Given a flag, put F_0=0 and F_i equal to its ith object for i>0. Recover A_(i,j)=cofib(F_i→F_j), including zero diagonal entries. The cofiber universal properties make every comparison map and coherent diagram filler unique up to a contractible space. Restriction and cofiber completion are inverse equivalences. The target flag category is stable pointwise, proving stability of S_n.

## Depends on

- [Gap Category](../../../../Topology/not-yet-classified/stable-infinity-sconstruction/gap-category.md)
- [Stable Infinity Category](../../../../Topology/not-yet-classified/stable-infinity-category-models/stable-infinity-category.md)

## Proof depends on

- [Colimit in an infinity-category](../../infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)
- [Cofibers form a functor on arrows](../../stable-infinity-categories/cofiber-composition/cofiber-functor.md)

## Sources

- Andrew Blumberg, David Gepner and Gonçalo Tabuada, A universal characterization of higher algebraic K-theory, Geometry & Topology 17 (2013), 733–838, DOI 10.2140/gt.2013.17.733 — [source edition](https://msp.org/gt/2013/17-2/gt-v17-n2-p03-s.pdf), Lemma 7.3 and Remark 7.4, printed p790; the pointed hypothesis is supplied here by stability.
