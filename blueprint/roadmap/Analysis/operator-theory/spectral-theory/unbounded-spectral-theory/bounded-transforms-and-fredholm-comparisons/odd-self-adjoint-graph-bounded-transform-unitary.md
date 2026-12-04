# The bounded transform gives a unitary graph realization of an odd self-adjoint operator

Let D be densely defined self-adjoint on a complex Hilbert space H and let Γ be a bounded self-adjoint involution preserving Dom(D), with DΓ=−ΓD there. Write $H_\pm=\ker(\Gamma\mp I)$ and $D_+:\operatorname{Dom}(D)\cap H_+\to H_-$. Put $S=(1+D^2)^{-1/2}$ and $f(D)=D(1+D^2)^{-1/2}$. Then

$$U_+:H_+\to G_{D_+}, U_+x=(Sx,f(D)x)$$

is unitary and $(D_+)_gU_+=f(D)_+$. The graph-domain D_+ is Fredholm exactly when the bounded map f(D)_+ is Fredholm, and when these equivalent Fredholm conditions hold, their indices agree.

## Proof sketch

The graded restrictions are closed and densely defined, since D is closed and its domain is stable under Γ. Spectral integration gives Dom√(1+D²)=DomD and S maps H onto that domain. Its norm identity is ||Sx||²+||f(D)x||²=||x||². Even functions commute with Γ and odd functions anticommute with it, by uniqueness/covariance of the self-adjoint spectral resolution. Thus U_+ has the specified graph target. Its inverse maps (y,Dy) to √(1+D²)y, whose domain and value are supplied by the exact spectral product theorem. The coordinate equation follows immediately; a unitary change of domain preserves range, kernel and the Fredholm index.

## Depends on

- [The graph-Hilbert realization of a closed Fredholm operator](closed-operator-graph-fredholm-realization.md)
- [Arbitrary-Hilbert self-adjoint spectral resolution](../unbounded-self-adjoint-spectral-resolution.md)
- [Self-adjointness of real measurable spectral integrals](../unbounded-real-borel-calculus.md)

## Proof depends on

- [Exact domains of products of real spectral integrals](../spectral-integral-product-domain.md)
- [The spectral-integral norm identity](../spectral-integral-norm-identity.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics99, AMS, 2009, author edition dated12February2009 — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Theorem3.1, Lemma3.5 and maximal spectral domains(3.22)–(3.28)/(3.39), pp.90–94; graph norm, p.64. The unitary is the displayed spectral identity.
- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences122, Springer, 2006, corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), Self-adjoint spectral calculus, I.7.4.1–5, pp.34–35; graph construction, I.7.3.5, p.33.
