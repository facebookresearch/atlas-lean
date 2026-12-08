
# An integral identity for products of integrals

Let $f$, $g$, $h$ and $z$ be real-valued Lebesgue integrable functions on $[a, b]$ such that the products $fg$, $zh$, $fh$ and $gz$ are integrable. Then

$$\int_a^b fg \int_a^b zh - \int_a^b fh \int_a^b gz = \iint_{s < t} \bigl(f(s) z(t) - f(t) z(s)\bigr) \bigl(g(s) h(t) - g(t) h(s)\bigr)\, ds\, dt,$$

where $s < t$ denotes the set $\{(s, t) \in [a, b]^2 : s < t\}$.

## Expansion

Statement prerequisites:

None: the identity concerns integrals on an interval; it uses no other page of the graph.

Proof prerequisites:

The proof is a computation; it cites no outside theorem.

Write the left side as the double integral over $[a, b]^2$ of $f(s) g(s) z(t) h(t) - f(s) h(s) g(t) z(t)$, split it into the parts $s < t$ and $s > t$ (the diagonal has measure zero), and exchange $s$ and $t$ in the second part. The integrand over $s < t$ becomes

$$f(s) z(t) g(s) h(t) + f(t) z(s) g(t) h(s) - f(s) z(t) g(t) h(s) - f(t) z(s) g(s) h(t),$$

which is the product on the right.

## Sources
- H. Chade, "Matching with noise and the acceptance curse", *Journal of Economic Theory* 129(1):81–113, 2006, <https://doi.org/10.1016/j.jet.2005.01.008> (version read: the typeset journal article): Section 3.2, Lemma 1 (p. 92), and its proof in the Appendix. The source requires only that $f$, $g$, $h$ and $z$ be integrable; this page assumes the products integrable as well.
