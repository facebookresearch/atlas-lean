# Spectral integration against a projection-valued measure

Let $P$ be a projection-valued measure on $(X,\Sigma)$ acting on a complex Hilbert space $H$. For a bounded measurable function $g:X\to\mathbb C$, define the bounded operator $g(P)$ by

$$\langle x,g(P)y\rangle=\int_Xg\,d\mu_{x,y}\quad(x,y\in H).$$

For a measurable real-valued function $g$, put

$$D_g=\{y\in H:\int_X|g|^2\,d\mu_y<\infty\}.$$

Let $g_n=g\,1_{\{|g|\le n\}}$. On $D_g$ define $g(P)y$ as the norm limit of $g_n(P)y$. No separability or boundedness of $g$ is imposed in this second construction.

## Remarks

The following existence and calculus properties are background results, not additional clauses of the definition.

The bounded sesquilinear form and Hilbert-space Riesz representation determine this operator uniquely. The resulting map on bounded measurable functions is unital, complex-linear, multiplicative, and sends complex conjugation to the adjoint.

The square-integrability condition makes these approximants Cauchy. This is the maximal spectral-integral domain.

## Depends on

- [Projection-valued measures](projection-valued-measures.md)
- [Hilbert-space Riesz representation](../../hilbert-spaces/riesz-representation-hilbert.md)

## Proof depends on

- [Cauchy–Schwarz](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Bounded Hilbert adjoints](../bounded-operators/operators-on-hilbert-space/adjoints-of-bounded-operators/hilbert-adjoint-operator.md)

## Sources

- John B. Conway, *A Course in Functional Analysis*, second edition, Graduate Texts in Mathematics 96, Springer, 1990, Chapter IX, §1, Proposition 1.10, identity (1.11) and Proposition 1.12: the bounded measurable spectral integral and its star-representation properties on an arbitrary measurable space and Hilbert space.
- The same book, Chapter X, §4, equations (4.5)–(4.6), Theorem 4.7(a,b): the maximal square-integrability domain and the coefficient and norm identities. Theorem 4.10(a) states the adjoint identity $ρ(g)^*=ρ(\overline g)$; its real-valued specialization gives self-adjointness. The product-domain formula is Theorem 4.10(b), and the squared-modulus identity is Theorem 4.10(d).

With the second-variable-linear convention here, $\langle u,v\rangle_2=\langle v,u\rangle_1$ and $\mu_{x,y}=E_{y,x}$. Thus Conway's coefficient identity $\langle g(P)y,x\rangle_1=\int g\,dE_{y,x}$ becomes $\langle x,g(P)y\rangle_2=\int g\,d\mu_{x,y}$.
