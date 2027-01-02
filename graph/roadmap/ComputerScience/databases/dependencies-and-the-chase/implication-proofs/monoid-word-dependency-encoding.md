# Dependencies encoding monoid word equations

Let $\Gamma$ be a finite alphabet, let $E$ be a finite list of equations $\alpha_i=\beta_i$ ($1\le i\le n$) between words in $\Gamma^*$, and let $e$ be one more equation $\alpha=\beta$ between words in $\Gamma^*$. A *prefix* is a prefix of one of the words $\alpha_1,\dots,\alpha_n,\beta_1,\dots,\beta_n,\alpha,\beta$; the empty word $\varepsilon$ and the whole words count. Write $x$ and $y$ for two fixed symbols used only in attribute names.

The *encoding schema* of $(\Gamma,E,e)$ has one relation symbol $R$, with the attributes

- $A_\gamma$ for each prefix $\gamma$;
- $A_x$, $A_y$ and $A_{xy}$;
- $A_{ya}$ and $A_{xya}$ for each letter $a\in\Gamma$.

The *encoding dependencies* $\Sigma$ on this schema are the following, taken for every prefix $\gamma$, every letter $a\in\Gamma$ and every $i$ with $1\le i\le n$:

1. the functional dependency $\emptyset\to A_\gamma$, with empty left side, which says that all rows agree on $A_\gamma$;
2. the functional dependency $A_xA_y\to A_{xy}$;
3. the functional dependency $A_y\to A_{ya}$;
4. the inclusion dependency $R[A_\varepsilon]\subseteq R[A_y]$;
5. the inclusion dependency $R[A_\gamma,A_{\gamma a}]\subseteq R[A_y,A_{ya}]$, whenever $\gamma a$ is also a prefix;
6. the inclusion dependency $R[A_{xy},A_{xya}]\subseteq R[A_y,A_{ya}]$;
7. the inclusion dependency $R[A_x,A_{ya},A_{xya}]\subseteq R[A_x,A_y,A_{xy}]$;
8. the inclusion $R[A_y,A_\varepsilon,A_y]\subseteq R[A_x,A_y,A_{xy}]$, which says that for every row $t$ some row $s$ has $s(A_x)=t(A_y)$, $s(A_y)=t(A_\varepsilon)$ and $s(A_{xy})=t(A_y)$;
9. the inclusion dependency $R[A_{\alpha_i}]\subseteq R[A_{\beta_i}]$.

The *target* of the encoding is the inclusion dependency $\sigma$ given by $R[A_\alpha]\subseteq R[A_\beta]$.

## Depends on

- [Functional and inclusion dependencies on a schema](../dependency.md)

## Proof depends on

None.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, [*Foundations of Databases*](https://webdam.di.ens.fr/Alice/pdfs/all.pdf), Addison-Wesley, 1995, proof of Theorem 9.2.4(a), the schema and the dependency list, pp. 200–201.
- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, the authors' online version of the book, PDF of 17 February 2010 (SHA-256 5d633e4514799a123616c565beeaa498d9900f615969273b320a969fb0c336a0), read; published by Addison-Wesley, 1995.
