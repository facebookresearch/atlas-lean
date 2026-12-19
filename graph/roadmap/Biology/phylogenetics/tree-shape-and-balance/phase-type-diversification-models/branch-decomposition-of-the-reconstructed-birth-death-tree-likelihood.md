# Branch decomposition of the reconstructed birth–death tree likelihood

Let $\lambda>0$ and $\mu\ge0$ be speciation and extinction rates with $\lambda\ne\mu$, let $t\ge0$, and let $T$ be a finite planar binary tree with real node ages that is admissible at age $t$. Here $T$ is *admissible at age $t$* when, recursively, a single tip is admissible at age $t$ exactly when $t\ge0$, and a tree whose root has age $x$ and subtrees $L$ and $R$ is admissible at age $t$ exactly when $0<x<t$ and both $L$ and $R$ are admissible at age $x$. Write $\ell$ for its number of tips and $k$ for its number of internal nodes. The *internal branches* of $T$ at age $t$ form the list of pairs (endpoint age, length) that is empty for a single tip and, for a tree whose root has age $x$ and subtrees $L$ and $R$, is the pair $(x,t-x)$ (the stem) followed by the internal branches of $L$ and then those of $R$ at age $x$. The *pendant branch lengths* of $T$ at age $t$ form the list that is $(t)$ for a single tip and, for a tree whose root has age $x$ and subtrees $L$ and $R$, is those of $L$ followed by those of $R$ at age $x$.

Let $E(z)$ be the probability that the linear birth–death process with these rates, started from one lineage, is extinct by time $z$ (Kendall's extinction probability), let $N(z)=e^{-(\lambda+\mu)z}$, and let

$$G_x(z)=\Bigl(\frac{\lambda-\mu e^{(\mu-\lambda)x}}{\lambda-\mu e^{(\mu-\lambda)(z+x)}}\Bigr)^2e^{(\mu-\lambda)z},\qquad D(z)=\Bigl(\frac{(\lambda-\mu)e^{\mu z}}{\lambda-\mu e^{(\mu-\lambda)z}}\Bigr)^2e^{-(\lambda+\mu)z}.$$

The hidden-birth series terms are $h^{(x)}_0(z)=N(z)$ and $h^{(x)}_{n+1}(z)=\int_{[0,z]}2\lambda\,N(s)\,E(x+z-s)\,h^{(x)}_n(z-s)\,ds$. The truncated first-event densities are $f_0(t,T)=0$,

$$f_{n+1}(t,\mathrm{tip})=N(t)+\int_{[0,t]}2\lambda\,N(s)\,E(t-s)\,f_n(t-s,\mathrm{tip})\,ds,$$

and, for a tree $T$ whose root has age $x$ and subtrees $L$ and $R$,

$$f_{n+1}(t,T)=\lambda\,N(t-x)\,f_n(x,L)\,f_n(x,R)+\int_{[0,t-x]}2\lambda\,N(s)\,E(t-s)\,f_n(t-s,T)\,ds,$$

each integral with respect to Lebesgue measure. The first-event tree density $f(t,T)$ is $\lim_{n\to\infty}f_n(t,T)$, the reconstructed-tree likelihood is $\mathcal L(T)=(\ell-1)!\,f(t,T)$, the three-tip first-event likelihood is $\mathcal L_3(x_1,x_2)=2\,f(x_2,\mathrm{tip})\,f(x_2,T_{x_1})$ with $T_{x_1}$ the tree whose root has age $x_1$ and two tips, and, with $r=\lambda-\mu$ and $A(u)=\lambda-\mu e^{-ru}$, the Nee three-tip likelihood is $\mathcal L_{\mathrm{Nee}}(x_1,x_2)=2\lambda\,r^4\,e^{-r(x_1+2x_2)}/\bigl(A(x_1)^2A(x_2)^2\bigr)$. Then:

1. $k=\ell-1$, the list of internal branches of $T$ at age $t$ (the stem included) has $k$ entries, and the list of pendant branch lengths has $\ell$ entries.
2. The truncated first-event densities $f_n(t,T)$ converge, as $n\to\infty$, to the first-event tree density $f(t,T)$.
3. The reconstructed-tree likelihood factorizes over branches:

$$\mathcal L(T)=(\ell-1)!\prod_{(x,z)}\lambda\,G_x(z)\prod_{\tilde b}D(\tilde b),$$

   the first product over the internal branches $(x,z)$ of $T$ at age $t$ (endpoint age $x$, length $z$) and the second over its pendant branch lengths $\tilde b$, each with repetition.
4. For every $z\ge0$, $E(z)=\dfrac{\mu-\mu e^{(\mu-\lambda)z}}{\lambda-\mu e^{(\mu-\lambda)z}}$.
5. $G_x(0)=1$ for every $x$ with $0\le x\le t$, and $D(0)=1$.
6. For all $x,z\ge0$ with $x+z\le t$, the series $\sum_{n\ge0}h^{(x)}_n(z)$ has sum $G_x(z)$, $0\le G_x(z)\le1$, and $G_x$ has derivative $-(\lambda+\mu)G_x(z)+2\lambda\,G_x(z)\,E(z+x)$ at $z$.
7. For every $z$ with $0\le z\le t$, the series $\sum_{n\ge0}h^{(0)}_n(z)$ has sum $D(z)$, $0\le D(z)\le1$, and $D$ has derivative $-(\lambda+\mu)D(z)+2\lambda\,E(z)\,D(z)$ at $z$.
8. For all $x_1,x_2$ with $0<x_1<x_2$, the three-tip first-event likelihood satisfies $\mathcal L_3(x_1,x_2)=2\bigl(\lambda\,G_{x_1}(x_2-x_1)\bigr)D(x_2)\,D(x_1)^2$, $1-E(x_2)>0$, and the Nee three-tip likelihood satisfies $\mathcal L_{\mathrm{Nee}}(x_1,x_2)=\mathcal L_3(x_1,x_2)/(1-E(x_2))^2$.

## Remarks

The source's claims beyond the statement above. Soewongsono, Holland and O'Reilly (2022, §2.4) read $G_x(b)$ as the probability that a reconstructed internal branch persists for length $b$ with all hidden side branches going extinct before the present, and $D(\tilde b)$ as the corresponding probability for a pendant branch that survives to the present. In their three-tip example (Eq. (27)) the incoming root edge is ignored and a single factor $\lambda$ remains, and conditioning both root lineages to survive gives the reconstructed-tree likelihood of Nee, May and Harvey (1994, Eq. (20)).

## Sources

- A. C. Soewongsono, B. R. Holland, M. M. O'Reilly, "The shape of phylogenies under phase-type distributed times to speciation and extinction", Bulletin of Mathematical Biology 84(10) (2022) 118, <https://doi.org/10.1007/s11538-022-01072-w>, PMCID PMC9474389. Section 2.4, Eqs. (19)–(26) and (27), with derivations in Appendices 6.4–6.5.
