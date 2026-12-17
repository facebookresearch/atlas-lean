# A database satisfying the encoding yields a monoid

Let $\Gamma$, $E$, $e$, the relation symbol $R$ and the dependencies $\Sigma$ be as in the [encoding](monoid-word-dependency-encoding.md) of $(\Gamma,E,e)$. Let $I$ be a nonempty relation over $R$, finite or infinite, that [satisfies](../holds-in-2.md) every dependency of $\Sigma$, and write $I[A]$ for the set of entries of $I$ at an attribute $A$.

Then there are a subset $H$ of the [active domain](../active-domain.md) of $I$, a binary operation $\circ$ on $H$ making $(H,\circ)$ a monoid, and a surjective monoid homomorphism $h:\Gamma^*\to(H,\circ)$ such that $I[A_\gamma]=\{h(\gamma)\}$ for every prefix $\gamma$. In particular $h(\alpha_i)=h(\beta_i)$ for every equation $\alpha_i=\beta_i$ of $E$. If $I$ is finite, $H$ is finite.

## Depends on

- [Dependencies encoding monoid word equations](monoid-word-dependency-encoding.md)
- [Satisfaction of a schema dependency](../holds-in-2.md)
- [Active domain](../active-domain.md)

## Proof depends on

None.

## Expansion

- Define $h(\varepsilon)$ as the common entry of the column $A_\varepsilon$, and, given $h(v)$ and a letter $a$, define $h(va)$ as $t(A_{ya})$ for a row $t$ with $t(A_y)=h(v)$ (Abiteboul, Hull and Vianu, 1995, proof of Theorem 9.2.4(a), p. 201).
- Prove by induction on $v$ that such a row exists, that the value $h(va)$ does not depend on its choice (functional dependency 3), and that $h(v)\in I[A_y]$ for every word $v$ (inclusions 4 and 7) (Abiteboul, Hull and Vianu, 1995, proof of Theorem 9.2.4(a), p. 201).
- Prove by induction on $v$ that for all words $u,v$ some row of $I$ takes the values $h(u)$, $h(v)$, $h(uv)$ at $A_x$, $A_y$, $A_{xy}$, starting from inclusion 8 and stepping from $v$ to $va$ with inclusions 6 and 7 (Abiteboul, Hull and Vianu, 1995, proof of Theorem 9.2.4(a), pp. 201–202).
- Set $H=h(\Gamma^*)$ and define $a\circ b=c$ when some row takes the values $a$, $b$, $c$ at $A_x$, $A_y$, $A_{xy}$; prove from the previous step and functional dependency 2 that this defines a binary operation on $H$ with $h(u)\circ h(v)=h(uv)$ for all words $u,v$ (Abiteboul, Hull and Vianu, 1995, proof of Theorem 9.2.4(a), p. 202).
- Deduce that $\circ$ is associative with two-sided identity $h(\varepsilon)$, so that $(H,\circ)$ is a monoid and $h$ a surjective homomorphism onto it (stated without proof in Abiteboul, Hull and Vianu, 1995, proof of Theorem 9.2.4(a), p. 202).
- Prove by induction on the prefix $\gamma$ that $I[A_\gamma]=\{h(\gamma)\}$, using functional dependency 1, inclusion 5 and functional dependency 3 (not covered in Abiteboul, Hull and Vianu, 1995, proof of Theorem 9.2.4(a), p. 202, which states the cases of the words $\alpha_i$, $\beta_i$, $\alpha$ and $\beta$ without proof and does not treat the other prefixes).
- Deduce $h(\alpha_i)=h(\beta_i)$ from the inclusions 9 and the previous step (Abiteboul, Hull and Vianu, 1995, proof of Theorem 9.2.4(a), p. 202).
- Prove that $H$ is finite when $I$ is finite, since $H$ lies in the active domain of $I$ (stated without proof in Abiteboul, Hull and Vianu, 1995, proof of Theorem 9.2.4(a), p. 202).

## Sources

- S. Abiteboul, R. Hull and V. Vianu, [*Foundations of Databases*](https://webdam.di.ens.fr/Alice/pdfs/all.pdf), Addison-Wesley, 1995, proof of Theorem 9.2.4(a), pp. 201–202, which states $I[A_\gamma]=\{h(\gamma)\}$ only for the words $\alpha_i$, $\beta_i$, $\alpha$ and $\beta$; the statement above goes beyond the proof for the other prefixes.
