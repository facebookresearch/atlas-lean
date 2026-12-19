# Binary margin condition including Bayes ties

For the metric binary law of nearest neighbor voting, put $m(x)=|\eta(x)-1/2|$. The $\beta$-margin condition, for $\beta\ge0$, requires a constant $C>0$ such that for every $t\ge0$,

$$
\mu\{x\in\mathcal X:m(x)\le t\}\le C t^\beta.
$$

The measured set includes points with $\eta(x)=1/2$. For $\beta=0$ the bound is the constant $C$.

## Depends on

- [Nearest neighbor voting, Bayes disagreement and risk](nearest-neighbor-vote-and-risk.md)

## Proof depends on

None.

## Sources

- K. Chaudhuri and S. Dasgupta, [*Rates of convergence for nearest neighbor classification*](https://proceedings.neurips.cc/paper_files/paper/2014/file/2b764b803acec2d590f02b160f8a3700-Paper.pdf), Advances in Neural Information Processing Systems 27 (2014), §2.2.3, p. 6; [proceedings supplement](https://proceedings.neurips.cc/paper_files/paper/2014/file/2b764b803acec2d590f02b160f8a3700-Supplemental.zip), `nips-full.pdf`, §C.3, (6), p. 15.
