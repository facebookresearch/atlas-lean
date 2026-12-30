# Uniform and cyclic solutions of RS systems

This page concerns responsive/signaling (RS) feedback models of the cell cycle. It asks whether they have periodic solutions in which the cells, or equal clusters of cells, are spread around the cycle and follow one another in turn.

**Setting.** Represent the cell cycle as the circle $[0,1)$ with $1\equiv0$, traversed in the direction of increasing phase. Cell $i$ of a culture of $n$ cells has phase $x_i$, and

$$\frac{dx_i}{dt}=1+a(x_i,\bar x),$$

where $\bar x$ is the state of all cells. This is a **responsive/signaling (RS) feedback system** if:

- (H1) a responsive interval $R=[r,1)$ directly precedes a signaling interval $S=[0,s)$, with $0<s<r<1$;
- (H2) $a(x_i,\bar x)=0$ unless $x_i\in R$ and some cell lies in $S$;
- (H3) $0<v_{\min}\le1+a\le v_{\max}$ for constants $v_{\min}$ and $v_{\max}$ and all $x_i$ and $\bar x$;
- (H4) the feedback is monotone, so adding a cell to $S$ increases $|a|$ on $R$;
- (H5) $a$ is smooth in the interiors of $R$ and $S$, with one-sided derivatives at their boundaries.

A *cluster* is a set of cells with the same phase.

A *uniform solution* is a solution, with the cells labelled $0,\dots,n-1$ in order along the circle, for which there is $d>0$ with $x_i(d)=x_{i+1}(0)$ for $i=0,\dots,n-2$ and $x_{n-1}(d)=x_0(0)$ (mod 1). For a divisor $k$ of $n$, a *cyclic $k$-cluster solution* is a solution whose cells form $k$ clusters of $n/k$ cells each, at phases $y_0,\dots,y_{k-1}$ in order along the circle, for which there is $d>0$ with $y_j(d)=y_{j+1}(0)$ for $j=0,\dots,k-2$ and $y_{k-1}(d)=y_0(0)$ (mod 1).

## Depends on

None.

## Proof depends on

None.

## Expansion

A source check should state whether the source's definitions require distinct phases (strict cyclic order of the cells, exactly $k$ phase classes) and, with the source's definitions, its existence result for uniform and cyclic $k$-cluster solutions.

## Sources

- Todd Young, Bastien Fernandez, Richard Buckalew, Gregory Moses and Erik Boczko, "Clustering in Cell Cycle Dynamics with General Response/Signaling Feedback", *Journal of Theoretical Biology* 292 (2012), 103–115, Definition 1.1 (RS-feedback system, (H1)–(H5)), Proposition 2.5, <https://doi.org/10.1016/j.jtbi.2011.10.002>. Preprint version: arXiv:1111.6818 (2011), <https://doi.org/10.48550/arXiv.1111.6818>.
