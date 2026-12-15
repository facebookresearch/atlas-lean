# The unique disc automorphism interchanging two distinct points

Given distinct points $a,b$ in the open unit disc $\mathbb D$, there is exactly one biholomorphic map $F:\mathbb D\to\mathbb D$ with both $F(a)=b$ and $F(b)=a$. Prescribing only the image of $a$ is not the same condition.

## Depends on

- [Open unit disc](../geometric-function-theory/riemann-mapping-theorem/unit-disk.md): both prescribed points are interior.
- [Biholomorphic maps between open sets of the plane](../geometric-function-theory/riemann-mapping-theorem/is-biholomorphic-on.md): an automorphism here is a holomorphic bijection of the disc onto itself with a holomorphic inverse.

## Proof depends on

- [Automorphisms of the open unit disc](../geometric-function-theory/unit-disc-automorphisms.md): write $S_t(z)=(t-z)/(1-\bar t z)$ for $t\in\mathbb D$. This automorphism is its own inverse and interchanges $t$ and $0$. Set $c=S_a(b)$; then $c\ne0$, since $a\ne b$. The composition $S_a\circ S_c\circ S_a$ interchanges $a$ and $b$. Conversely, if $F$ interchanges them, $H=S_a\circ F\circ S_a$ interchanges $0$ and $c$. By the classification, $H=\lambda S_t$ for some $|\lambda|=1$. Its zero at $c$ forces $t=c$, and $H(0)=c$ now gives $\lambda c=c$. Since $c\ne0$, $\lambda=1$. Conjugating back gives the same $F$ as in the construction.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=89), v1.10 (November 5, 2026), §3.5. The exchange assertion is posed as an exercise in Exercise 3.5.6, printed p. 89. Propositions 3.5.2–3, pp. 88–89, give the disc automorphisms and their classification up to rotation. The proof above uses $S_t=-\phi_t$ in Lebl’s notation.
