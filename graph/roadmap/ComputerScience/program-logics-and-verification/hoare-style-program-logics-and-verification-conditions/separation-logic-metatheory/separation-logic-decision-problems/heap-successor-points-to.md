# Points-to between heap successors

Let $V$ and $L$ be countably infinite sets of program variables and locations, respectively. For a store $s:V\to L$, a partial function $h:L\rightharpoonup L$ with finite domain, and variables $x,y\in V$ that need not be distinct, the predicate $n(x)\hookrightarrow n(y)$ holds in $(s,h)$ exactly when $s(x),s(y)\in\operatorname{dom}(h)$, $h(s(x))\in\operatorname{dom}(h)$, and $h(h(s(x)))=h(s(y))$. The heap may contain other cells.

## Depends on

None.

## Proof depends on

None.

## Sources

- Stéphane Demri, Étienne Lozes and Alessio Mansutti, "The Effects of Adding Reachability Predicates in Quantifier-Free Separation Logic", ACM Transactions on Computational Logic 22(2) (2021), doi:10.1145/3448269, arXiv:1810.05410v2, Section 3.2, satisfaction clause for points-to between successors.
