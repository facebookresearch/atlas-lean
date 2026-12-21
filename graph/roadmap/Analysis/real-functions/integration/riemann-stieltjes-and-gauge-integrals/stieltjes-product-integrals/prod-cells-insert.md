# Cell products after inserting a point

For a finite set $P \subseteq \mathbb{R}$ let $\operatorname{prev}_P(x)$ be the largest element of $P$ below $x$ (or $x$ if there is none). Let $p \notin P$, let $v \in P$ be the least element of $P$ above $p$, and suppose $P$ has an element below $p$. For every $\varphi : \mathbb{R}^2 \to \mathbb{R}$,

$$\prod_{x \in P \cup \{p\}} \varphi(\operatorname{prev}_{P \cup \{p\}}(x), x) = \Bigl(\prod_{x \in P \setminus \{v\}} \varphi(\operatorname{prev}_P(x), x)\Bigr)\, \varphi(\operatorname{prev}_P(p), p)\, \varphi(p, v).$$
