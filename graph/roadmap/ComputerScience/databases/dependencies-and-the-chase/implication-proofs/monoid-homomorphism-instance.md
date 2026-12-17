# The instance of a monoid homomorphism satisfies the encoding

Let $\Gamma$, $E$, $e$, the relation symbol $R$, the dependencies $\Sigma$ and the target $\sigma$ be as in the [encoding](monoid-word-dependency-encoding.md) of $(\Gamma,E,e)$, where $e$ is $\alpha=\beta$. Let $M$ be a monoid, written multiplicatively, and let $h:\Gamma^*\to M$ be a monoid homomorphism with $h(\alpha_i)=h(\beta_i)$ for every equation $\alpha_i=\beta_i$ of $E$.

For words $u,v\in\Gamma^*$, let $t_{u,v}$ be the row over $R$ with

$$
t_{u,v}(A_\gamma)=h(\gamma),\quad t_{u,v}(A_x)=h(u),\quad t_{u,v}(A_y)=h(v),\quad t_{u,v}(A_{xy})=h(uv),
$$

$$
t_{u,v}(A_{ya})=h(va),\quad t_{u,v}(A_{xya})=h(uva)
$$

for every prefix $\gamma$ and every letter $a\in\Gamma$, and let $I_{M,h}$ be the relation over $R$ whose rows are the $t_{u,v}$, $u,v\in\Gamma^*$. Its values lie in $h(\Gamma^*)$. Then $I_{M,h}$ [satisfies](../holds-in-2.md) every dependency of $\Sigma$. If $h(\alpha)\ne h(\beta)$, then $I_{M,h}$ does not satisfy $\sigma$. If $M$ is finite, $I_{M,h}$ has finitely many rows.

## Depends on

- [Dependencies encoding monoid word equations](monoid-word-dependency-encoding.md)
- [Satisfaction of a schema dependency](../holds-in-2.md)

## Proof depends on

None.

## Expansion

- Prove that $I_{M,h}$ satisfies the functional dependencies 1–3 of the encoding: the column $A_\gamma$ is constant with value $h(\gamma)$, the entry at $A_{xy}$ is the product $h(u)h(v)$ of the entries at $A_x$ and $A_y$, and the entry at $A_{ya}$ is the product $h(v)h(a)$ of the entry at $A_y$ and $h(a)$ (stated without proof in Abiteboul, Hull and Vianu, 1995, proof of Theorem 9.2.4(a), p. 201).
- Prove that $I_{M,h}$ satisfies the inclusions 4–8 of the encoding by exhibiting, for each row, a row of $I_{M,h}$ with the required values: $t_{u,\varepsilon}$ for 4, $t_{u,\gamma}$ for 5, $t_{u,uv}$ for 6 at the row $t_{u,v}$, $t_{u,va}$ for 7 and $t_{v,\varepsilon}$ for 8 (stated without proof in Abiteboul, Hull and Vianu, 1995, proof of Theorem 9.2.4(a), p. 201).
- Prove that $I_{M,h}$ satisfies the inclusions 9, and violates $\sigma$ when $h(\alpha)\ne h(\beta)$, because the columns $A_{\alpha_i}$, $A_{\beta_i}$, $A_\alpha$ and $A_\beta$ are constant with values $h(\alpha_i)$, $h(\beta_i)$, $h(\alpha)$ and $h(\beta)$ (stated without proof in Abiteboul, Hull and Vianu, 1995, proof of Theorem 9.2.4(a), p. 201).
- Prove that $I_{M,h}$ has finitely many rows when $M$ is finite, since every row takes its values in the finite set $h(\Gamma^*)$ on a finite set of attributes (stated without proof in Abiteboul, Hull and Vianu, 1995, proof of Theorem 9.2.4(a), p. 202).

## Sources

- S. Abiteboul, R. Hull and V. Vianu, [*Foundations of Databases*](https://webdam.di.ens.fr/Alice/pdfs/all.pdf), Addison-Wesley, 1995, proof of Theorem 9.2.4(a), the instance $I_{M,h}$, pp. 200–202.
- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, the authors' online version of the book, PDF of 17 February 2010 (SHA-256 5d633e4514799a123616c565beeaa498d9900f615969273b320a969fb0c336a0), read; published by Addison-Wesley, 1995.
