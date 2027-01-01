# Conventions for tracial ultraproduct questions

A II$_1$ factor is a diffuse finite von Neumann factor with its normalized faithful normal trace $\tau$. The ultrafilter $\mathcal U$ is nonprincipal on $\mathbb N$ unless a question explicitly specifies otherwise. Embeddings of tracial von Neumann algebras preserve the unit and trace; group embeddings use the discrete group structure instead.

For a family $(N_n,\tau_n)$, its tracial ultraproduct is the quotient of operator-norm-bounded sequences by the ideal of sequences with $\lim_{n\to\mathcal U}\tau_n(x_n^*x_n)=0$. With a constant family this is $N^{\mathcal U}$. The matrix ultraproduct $\mathbb M^{\mathcal U}$ uses $N_n=M_n(\mathbb C)$ and $\tau_n=\operatorname{Tr}/n$, for positive matrix sizes. By contrast, $\mathbb M_{\mathcal U}$ is the quotient of operator-norm-bounded sequences by those with $\lim_{n\to\mathcal U}\|x_n\|=0$. These quotients are not identified.

$R$ denotes the separable hyperfinite II$_1$ factor, and $\mathbb F_n$ the free group on $n$ generators. Elementary equivalence of tracial factors means equality of their continuous first-order theories. The survey describes it by $N_1^{\mathcal U_1}\cong N_2^{\mathcal U_2}$ for some ultrafilters. That characterization agrees with equality of theories when arbitrary index sets are allowed (the continuous Keisler–Shelah theorem); its witness ultrafilters are not restricted by the default countable-index convention above. For separable factors, the continuum hypothesis is a sufficient assumption for the corresponding characterization using nonprincipal ultrafilters on $\mathbb N$; no necessity of that assumption is asserted. A question about elementary equivalence as $C^*$-algebras instead uses that language and the operator norm.

For $t>0$, $N^t$ denotes the usual tracial amplification (a corner of a matrix algebra over $N$, with the corner trace normalized). The fundamental group is $\mathcal F(N)=\{t>0:N^t\cong N\}$. A tensor product of factors means the spatial von Neumann tensor product, and a free product is with respect to the specified traces. In an amalgamated free product, $B$ is a common unital von Neumann subalgebra on which the traces agree, and $E_B$ is the trace-preserving conditional expectation onto $B$. These conventions follow Farah, Hart and Sherman III, Section 4, Ioana, Peterson and Popa, Section 1.1, and Ozawa and Popa, Section 2.1, in the editions listed below.

No separability assumption is added to a question that does not state it. Source-specific definitions and quantifier ambiguities are recorded on the affected questions; they must be settled before selecting a formal statement.

## Depends on

- [C*-algebra](../../../cstar-foundations/cstar-algebra.md)
- [Free group](../../../../../GroupTheory/free-groups/free-group.md)
- [Tracial group von Neumann algebra and ICC](../tracial-group-factor-rigidity/tracial-group-factor-and-isomorphism.md)
- [Tracial von Neumann algebras and the 2-norm](traces-quotients-and-corners/tracial-algebra.md)
- [Type II$_1$ factors](traces-quotients-and-corners/type-ii1-factor.md)
- [Tracial ultraproducts and ultrapowers](traces-quotients-and-corners/tracial-ultraproduct.md)
- [Operator-norm matrix ultraproduct](traces-quotients-and-corners/norm-matrix-ultraproduct.md)
- [Tracial amplification](traces-quotients-and-corners/tracial-amplification.md)
- [Fundamental group of a factor](traces-quotients-and-corners/fundamental-group.md)

## Proof depends on

No resolution of a question is assumed by these notation conventions.

## Expansion

- The continuous first-order languages of tracial von Neumann algebras and of C*-algebras, with their respective metrics.
- The continuous Keisler–Shelah characterization of elementary equivalence with unrestricted index sets, and the countable-index characterization for separable factors under the continuum hypothesis.
- The separable hyperfinite II$_1$ factor, spatial tensor products and tracial free products, including amalgamation with trace-preserving conditional expectations.

## Sources

- Srivatsav Kunnawalkam Elayavalli, [50 Open Problems: Ultraproduct II$_1$ factors, v3](https://arxiv.org/abs/2511.20377v3), opening conventions and the definitions surrounding the problems (2026-08-25).
- Kunnawalkam Elayavalli and Patchell, [Sequential commutation in tracial von Neumann algebras](https://doi.org/10.1016/j.jfa.2024.110719), Journal of Functional Analysis 288 (2025), 110719. Version read: [arXiv:2311.06392v4](https://arxiv.org/abs/2311.06392v4), Section 2.1, for tracial algebras and II$_1$ factors.
- Farah, Hart and Sherman, [Model theory of operator algebras III: elementary equivalence and II$_1$ factors](https://doi.org/10.1112/blms/bdu012), Bulletin of the London Mathematical Society 46 (2014), 609–628. Version read: [arXiv:1111.0998v1](https://arxiv.org/abs/1111.0998v1), Sections 2.2–2.3 for the two ultrapowers and theories, and Section 4 for amplification, fundamental groups and the CH comparison. The section numbers refer to that manuscript.
- Ben Yaacov, Berenstein, Henson and Usvyatsov, [Model theory for metric structures](https://doi.org/10.1017/CBO9780511735219.011), in *Model Theory with Applications to Algebra and Analysis II*, London Mathematical Society Lecture Note Series 350 (2008), 315–427. The continuous Keisler–Shelah characterization allows arbitrary index sets. Version read: authors' manuscript, Corollary 5.6 and Theorem 5.7.
- Farah, Hart and Sherman, [Model theory of operator algebras II: model theory](https://doi.org/10.1007/s11856-014-1046-7), Israel Journal of Mathematics 201 (2014), 477–505. Version read: [arXiv:1004.0741v5](https://arxiv.org/abs/1004.0741v5), Section 4, for saturation and the CH ultrapower consequence.
- Ioana, Peterson and Popa, [Amalgamated free products of weakly rigid factors and calculation of their symmetry groups](https://doi.org/10.1007/s11511-008-0024-5), Acta Mathematica 200 (2008), 85–153. Version read: [arXiv:math/0505589v6](https://arxiv.org/abs/math/0505589v6), Section 1.1, for the tracial amalgamated free product; the ordinary free product has $B=\mathbb C$.
- Ozawa and Popa, [On a class of II$_1$ factors with at most one Cartan subalgebra](https://doi.org/10.4007/annals.2010.172.713), Annals of Mathematics 172 (2010), 713–749. Version read: [arXiv:0706.3623v4](https://arxiv.org/abs/0706.3623v4), Section 2.1, for the trace-preserving conditional expectation.
- Ozawa, [Solid von Neumann algebras](https://doi.org/10.1007/BF02441087), Acta Mathematica 192 (2004), 111–117. Version read: [arXiv:math/0302082v2](https://arxiv.org/abs/math/0302082v2), introduction, for the von Neumann tensor-product notation used in the primeness definition.
- Primary-source question text is dedicated under [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/). The contextual explanations are independently written; the survey's dedication is not a blanket license for the other works cited here.
