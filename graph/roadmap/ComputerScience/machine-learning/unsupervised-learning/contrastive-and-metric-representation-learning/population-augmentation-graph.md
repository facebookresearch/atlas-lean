# Population augmentation graph

Let $P$ be a probability law on a finite set of natural inputs. For each input $z$ let $A(\cdot\mid z)$ be a probability law on a finite set of possible augmentations. Take as vertices the union $X$ of the supports of these laws for $z$ in the support of $P$. Write $N=|X|$.

The population augmentation graph $G$ has weight matrix $W$ given by

$$
w_{xx'}=\mathbb E_{z\sim P}\big[A(x\mid z)A(x'\mid z)\big]
\qquad (x,x'\in X).
$$

A positive entry gives an edge. The degree $w_x=\sum_{x'\in X}w_{xx'}$ counts $w_{xx}$ once. It is the marginal probability of $x$, so $w_x>0$ for every $x\in X$ by the choice of $X$. With $D=\operatorname{diag}(w_x:x\in X)$, the normalized adjacency matrix is

$$
\bar A=D^{-1/2}WD^{-1/2}.
$$

## Depends on

- [Degree](../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/degree.md)
- [Inv Sqrt Degree](../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/inv-sqrt-degree.md)

## Proof depends on

None.

## Sources

- J. Z. HaoChen, C. Wei, A. Gaidon and T. Ma, [*Provable Guarantees for Self-Supervised Deep Learning with Spectral Contrastive Loss*](https://proceedings.neurips.cc/paper_files/paper/2021/file/27debb435021eb68b3965290b5e24c49-Paper.pdf), Advances in Neural Information Processing Systems 34 (2021), §3 and §3.1, equations (2) and (3), pp. 4–5.
- HaoChen et al., [NeurIPS 2021 supplement](https://proceedings.neurips.cc/paper_files/paper/2021/file/27debb435021eb68b3965290b5e24c49-Supplemental.zip), `supp/main.pdf`, §C.1, proof of Lemma 3.2, p. 15 (pair and marginal probabilities).
