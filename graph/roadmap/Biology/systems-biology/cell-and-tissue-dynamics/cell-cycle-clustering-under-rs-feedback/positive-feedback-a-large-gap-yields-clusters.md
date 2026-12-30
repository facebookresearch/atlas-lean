# Positive feedback: a large gap yields clusters

This page concerns responsive/signaling (RS) feedback models of the cell cycle with positive feedback. It asks about the long-time behaviour of a solution that has at least one wide gap between adjacent cells.

**Setting.** Represent the cell cycle as the circle $[0,1)$ with $1\equiv0$, traversed in the direction of increasing phase. Cell $i$ of a culture of $n$ cells has phase $x_i$, and

$$\frac{dx_i}{dt}=1+a(x_i,\bar x),$$

where $\bar x$ is the state of all cells. This is a **responsive/signaling (RS) feedback system** if:

- (H1) a responsive interval $R=[r,1)$ directly precedes a signaling interval $S=[0,s)$, with $0<s<r<1$;
- (H2) $a(x_i,\bar x)=0$ unless $x_i\in R$ and some cell lies in $S$;
- (H3) $0<v_{\min}\le1+a\le v_{\max}$ for constants $v_{\min}$ and $v_{\max}$ and all $x_i$ and $\bar x$;
- (H4) the feedback is monotone, so adding a cell to $S$ increases $|a|$ on $R$;
- (H5) $a$ is smooth in the interiors of $R$ and $S$, with one-sided derivatives at their boundaries.

Here $|R|=1-r$ and $|S|=s$ are the lengths of $R$ and $S$. The feedback is *positive* if $a>0$ on $R$ whenever $S$ is occupied (cells in S phase accelerate cells late in G1).

A *cluster* is a set of cells with the same phase. The *gap* between two adjacent cells or clusters at $x_{i-1}$ and $x_i$ is the open arc from $x_{i-1}$ to $x_i$, in the direction of the flow, that contains no cells. Its width is $w_i=x_i-x_{i-1}$, measured along the flow. A cluster is *isolated* if the gaps on both sides of it have width at least $|R|+|S|$.

A solution is *periodic* if there is $T>0$ with $x_i(t+T)=x_i(t)$ (mod 1) for every cell $i$ and all $t$. A solution *converges* to a periodic solution if the distance between them, measured cell by cell on the circle, tends to $0$ as $t\to+\infty$.

**Proposition.** Consider an RS system with positive feedback. Any solution with at least one gap of width at least $|R|+|S|$ converges to a periodic solution made entirely of isolated clusters.

## Depends on

None.

## Proof depends on

- [Large gaps never shrink under positive feedback](large-gaps-never-shrink-under-positive-feedback.md)

## Sources

- Todd Young, Bastien Fernandez, Richard Buckalew, Gregory Moses and Erik Boczko, "Clustering in Cell Cycle Dynamics with General Response/Signaling Feedback", *Journal of Theoretical Biology* 292 (2012), 103–115, Definition 1.1 (RS-feedback system, (H1)–(H5)), Definition 2.3 ($M$), Proposition 3.4, <https://doi.org/10.1016/j.jtbi.2011.10.002>. Preprint version: arXiv:1111.6818 (2011), <https://doi.org/10.48550/arXiv.1111.6818>.
