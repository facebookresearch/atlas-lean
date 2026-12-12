# Error queries for a machine-run encoding

In the ancestor-path encoding, $Q_{\rm err}(z)$ is the disjunction of the error tests in Appendix C.1: a misplaced marker or tape symbol, consecutive `#` markers, a node above `END` or below `START`, a row identifier reused in different rows, or a column identifier repeated within one row. To make this test available at an output node $x$, the appendix gives the following three alternatives for $Q(x)$, where $\downarrow_+$ is the **proper** descendant relation:

$$
\begin{aligned}
 &\exists y,z\;(y\downarrow_+x\;\land\;y\downarrow_+z\;\land\;Q_{\rm err}(z)),\\
 &Q_{\rm err}(x),\\
 &\exists y\;(x\downarrow_+y\;\land\;Q_{\rm err}(y)).
\end{aligned}
$$

The three lines are joined by disjunction, not conjunction. The authors describe $Q$ as equivalent to a union of conjunctive queries.

## Depends on

- [Encoding a machine run on an ancestor path](run-encoding-on-an-ancestor-path.md)
- [Connected monadic Datalog and unions of conjunctive queries on data trees](connected-monadic-datalog-on-data-trees.md)
- [Data trees and proper descent](data-trees-for-monadic-datalog.md)

## Proof depends on

None (the displayed query defines $Q$ from $Q_{\rm err}$).

## Expansion

Distinguish detecting a local error from propagating it. In particular, the appendix's all-nodes propagation claim calls for an argument when the error is detected only at the root and the output node is a proper descendant.

## Sources

- Filip Mazowiecki, Joanna Ochremiak and Adam Witkowski, [*Eliminating Recursion from Monadic Datalog Programs on Trees*](https://doi.org/10.1007/978-3-662-48057-1_31), MFCS 2015, pp. 394–406. [Extended version, arXiv:1505.02444v1](https://arxiv.org/abs/1505.02444v1), Appendix C.1, rules (1)–(3) and the six error cases following them.
