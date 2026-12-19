# S-admissibility for a causal effect

Let $D$ be a selection diagram with selection variables $S$. For the effect of a
set $X$ of treatment variables on a set $Y$ of outcomes, form $D_{\bar X}$ by
removing all arrows into $X$, including those from selection variables. For the
path test, keep latent common causes explicit rather than abbreviating them by
bidirected edges.

A set $T$ is **S-admissible** for this effect if in $D_{\bar X}$ the set
$X\cup T$ d-separates $Y$ from $S$. Thus the conditioning set in the path test
includes $X$ even when $T$ is empty. The requirement that covariates precede
treatment is separate from this test.

## Depends on

- [Selection diagrams for two populations](selection-diagrams.md)
- [Mutilated network of a set intervention](causal-bayesian-networks/mutilate-set.md)
- [d-separation](causal-bayesian-networks/dseparated.md)

## Proof depends on

None.

## Sources

- J. Pearl and E. Bareinboim, [*External Validity: From Do-Calculus to Transportability Across Populations*](https://arxiv.org/pdf/1503.01603v1), Statistical Science 2014, electronic reprint, §§2.4 and 2.5, Figure 4 and §5, Definition 8, Corollary 1 and Example 7 (path test with $X$ in the conditioning set, and the separate pretreatment hypothesis).
- J. Pearl and E. Bareinboim, [*Transportability of Causal and Statistical Relations: A Formal Approach*](https://cdn.aaai.org/ojs/7861/7861-13-11389-1-2-20201228.pdf), AAAI 2011, p. 250, Definition 4 (earlier test with $T$ alone in the conditioning set).
