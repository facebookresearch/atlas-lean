# Shimura–Taniyama formula for CM abelian varieties

For a CM abelian variety $A$ of type $(K, \Phi)$ with good reduction at a prime $\mathfrak{P}$ of a number field $M \supseteq K^r$ above $p$, the Frobenius endomorphism $\pi \in \mathcal{O}_K$ generates the ideal $N_{\Phi^r}(N_{M/K^r}(\mathfrak{P}))$ in $\mathcal{O}_K$.

Let $(K, \Phi)$ be a primitive CM type of degree $2g$ with reflex type $(K^r, \Phi^r)$, and let $A$ be an abelian variety of dimension $g$ defined over a number field $M \supseteq K^r$ with complex multiplication by $\mathcal{O}_K$ of type $(K, \Phi)$. Let $\mathfrak{P}$ be a prime ideal of $\mathcal{O}_M$ above a rational prime $p$ at which $A$ has good reduction, with residue field cardinality $q = N_{M/\mathbb{Q}}(\mathfrak{P})$.

Let $\pi \in \mathcal{O}_K$ correspond to the $q$-power Frobenius endomorphism of the reduction $\bar{A}$ over $\mathcal{O}_M / \mathfrak{P}$, and let $N_{\Phi^r} : I(K^r) \to I(K)$ denote the type norm on fractional ideals induced by $\Phi^r$ (satisfying $N_{\Phi^r}(\alpha) = \prod_{\psi \in \Phi^r} \psi(\alpha)$ on $K^r$). Then the **Shimura–Taniyama formula** states that as ideals of $\mathcal{O}_K$,

$$
\pi \mathcal{O}_K = N_{\Phi^r}\!\left(N_{M/K^r}(\mathfrak{P})\right),
$$

and consequently the $p$-adic valuations of $\pi$ at primes $\mathfrak{p} \mid p$ of $K$ satisfy

$$
\frac{v_{\mathfrak{p}}(\pi)}{v_{\mathfrak{p}}(q)} = \frac{\#\{\varphi \in \Phi : \varphi \text{ induces } \mathfrak{p}\}}{[K_{\mathfrak{p}} : \mathbb{Q}_p]}.
$$

## Depends on

- [CM field, CM type, and reflex field](cm-type-and-reflex-field.md)
- [Potential good reduction of abelian varieties with complex multiplication](good-reduction-of-cm-abelian-varieties.md)

## Proof depends on

- [CM field, CM type, and reflex field](cm-type-and-reflex-field.md)
- [Potential good reduction of abelian varieties with complex multiplication](good-reduction-of-cm-abelian-varieties.md)

## Expansion

Break down into: (1) action of the reflex type norm $N_{\Phi^r}$ on ideal groups and ideles; (2) main theorem of complex multiplication describing the Galois action on torsion points of $A$; (3) reduction modulo $\mathfrak{P}$ and identification of the Frobenius ideal via the Artin symbol at $\mathfrak{P}$.

## Sources

- G. Shimura, *Abelian Varieties with Complex Multiplication and Modular Functions*, Princeton University Press, 1998, [doi:10.1515/9781400883943](https://doi.org/10.1515/9781400883943), Chapter III, Theorem 1 (Section 13.1).
- S. Lang, *Complex Multiplication*, Springer, 1983, [doi:10.1007/978-1-4612-5485-0](https://doi.org/10.1007/978-1-4612-5485-0), Chapter 3, Theorem 5.1.
