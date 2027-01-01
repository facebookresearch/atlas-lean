# Uniqueness of the coefficient-field action on a fixed Shimura quotient

**Lemma (in the setting of Shimura, §1, p. 526, Theorem 1(i)–(ii)).** Let $N$ be a positive integer, let $\Gamma$ be a group of level $N$, and let $J$ be the Jacobian of its modular curve over $\mathbb{Q}$. For each positive integer $n$, let $T_n$ be the Hecke operator on weight-two cusp forms for $\Gamma$ and $\xi_n$ the corresponding endomorphism of $J$. Let $f(z)=\sum_{n\geq 1}a_n e^{2\pi i n z}$ be a weight-two cusp form for $\Gamma$ with $a_1=1$ and $T_n f=a_n f$ for every $n$. Write $K=\mathbb{Q}(a_n\mid n\geq 1)$ for its coefficient field. Fix a quotient map $\nu:J\to A$ over $\mathbb{Q}$ by an abelian subvariety defined over $\mathbb{Q}$. There is at most one unital ring embedding $\theta:K\to\mathrm{End}(A)\otimes_{\mathbb{Z}}\mathbb{Q}$ such that

$$
\nu\circ\xi_n=\theta(a_n)\circ\nu \qquad (n\geq 1),
$$

where $\mathrm{End}(A)$ is the full endomorphism ring over $\mathbb{C}$, as in Shimura's Theorem 1(ii), and the equality is in $\mathrm{Hom}(J,A)\otimes_{\mathbb{Z}}\mathbb{Q}$ with homomorphisms likewise taken over $\mathbb{C}$.

## Proof sketch

If two embeddings satisfy the displayed relation, their values on $a_n$ have the same composite with $\nu$. Clear denominators and use the surjectivity of $\nu$ to see that the two values on $a_n$ agree. Both embeddings are unital, so they also agree on $\mathbb{Q}$; agreement on the generators $a_n$ then gives agreement on the field $K$.

## Depends on

- [Hecke endomorphisms $\xi_n$ of the Jacobian of a modular curve](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-endomorphisms-of-the-modular-jacobian.md)
- [Hecke operators $T_n$ on weight-two cusp forms for a group of level $N$](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md)
- [Quotient of an abelian variety by an abelian subvariety](../../abelian-varieties/rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md)

## Sources

- G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math. Soc. Japan 25 (1973), 523–544, <https://doi.org/10.2969/jmsj/02530523>: §1, p. 526, definition of $K$ immediately before Theorem 1 and conditions (i)–(ii) of Theorem 1.
