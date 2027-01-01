# A database satisfying the encoding yields a monoid

Let $\Gamma$, $E$, $e$, the relation symbol $R$ and the dependencies $\Sigma$ be as in the [encoding](monoid-word-dependency-encoding.md) of $(\Gamma,E,e)$. Let $I$ be a nonempty relation over $R$, finite or infinite, that [satisfies](../holds-in-2.md) every dependency of $\Sigma$, and write $I[A]$ for the set of entries of $I$ at an attribute $A$.

Then there are a subset $H$ of the [active domain](../active-domain.md) of $I$, a binary operation $\circ$ on $H$ making $(H,\circ)$ a monoid, and a surjective monoid homomorphism $h:\Gamma^*\to(H,\circ)$ such that $I[A_\gamma]=\{h(\gamma)\}$ for every prefix $\gamma$. If $I$ is finite, $H$ is finite.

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
- Deduce that $\circ$ is associative and that $h(\varepsilon)$ is a two-sided identity for $\circ$ (stated without proof in Abiteboul, Hull and Vianu, 1995, proof of Theorem 9.2.4(a), p. 202).
- Prove by induction on the prefix $\gamma$ that $I[A_\gamma]=\{h(\gamma)\}$, using functional dependency 1, inclusion 5 and functional dependency 3 (stated without proof in Abiteboul, Hull and Vianu, 1995, proof of Theorem 9.2.4(a), p. 202, only for the words $\alpha_i$, $\beta_i$, $\alpha$ and $\beta$; the step goes beyond the source for the other prefixes).
- Prove that $H$ is finite when $I$ is finite, since $H$ lies in the active domain of $I$ (stated without proof in Abiteboul, Hull and Vianu, 1995, proof of Theorem 9.2.4(a), p. 202).

## Sources

- S. Abiteboul, R. Hull and V. Vianu, [*Foundations of Databases*](https://webdam.di.ens.fr/Alice/pdfs/all.pdf), Addison-Wesley, 1995, proof of Theorem 9.2.4(a), pp. 201–202, which states $I[A_\gamma]=\{h(\gamma)\}$ only for the words $\alpha_i$, $\beta_i$, $\alpha$ and $\beta$; the statement above goes beyond the proof for the other prefixes.
- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, the authors' online version of the book, PDF of 17 February 2010 (SHA-256 5d633e4514799a123616c565beeaa498d9900f615969273b320a969fb0c336a0), read; published by Addison-Wesley, 1995.
