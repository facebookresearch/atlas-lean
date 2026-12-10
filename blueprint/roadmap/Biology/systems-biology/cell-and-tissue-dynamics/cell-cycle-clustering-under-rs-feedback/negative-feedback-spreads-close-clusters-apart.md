# Negative feedback spreads close clusters apart

This page concerns responsive/signaling (RS) feedback models of the cell cycle with negative feedback. It asks how the gap between two nearby clusters, cut off from all other cells, changes in time.

**Setting.** Represent the cell cycle as the circle $[0,1)$ with $1\equiv0$, traversed in the direction of increasing phase. Cell $i$ of a culture of $n$ cells has phase $x_i$, and

$$\frac{dx_i}{dt}=1+a(x_i,\bar x),$$

where $\bar x$ is the state of all cells. This is a **responsive/signaling (RS) feedback system** if:

- (H1) a responsive interval $R=[r,1)$ directly precedes a signaling interval $S=[0,s)$, with $0<s<r<1$;
- (H2) $a(x_i,\bar x)=0$ unless $x_i\in R$ and some cell lies in $S$;
- (H3) $0<v_{\min}\le1+a\le v_{\max}$ for constants $v_{\min}$ and $v_{\max}$ and all $x_i$ and $\bar x$;
- (H4) the feedback is monotone, so adding a cell to $S$ increases $|a|$ on $R$;
- (H5) $a$ is smooth in the interiors of $R$ and $S$, with one-sided derivatives at their boundaries.

Here $|R|=1-r$ and $|S|=s$ are the lengths of $R$ and $S$. The feedback is *negative* if $a<0$ on $R$ whenever $S$ is occupied.

A *cluster* is a nonempty set of cells with the same phase. The *gap* between two adjacent cells or clusters at $x_{i-1}$ and $x_i$ is the open arc from $x_{i-1}$ to $x_i$, in the direction of the flow, that contains no cells. Its width is $w_i=x_i-x_{i-1}$, measured along the flow. Two adjacent clusters are *closer than* $|R|+|S|$ if the gap that runs from one to the other with no cells between them, called the gap between them, has width less than $|R|+|S|$. The *other cells* are the cells outside the two clusters. The pair *remains isolated from the other cells* if, at all times, the gaps that separate the pair from the other cells have width at least $|R|+|S|$.

**Proposition.** Consider an RS system with negative feedback in which at least one cell lies outside the two clusters considered. If two clusters are closer than $|R|+|S|$ and remain isolated from the other cells, the gap between them increases and converges to $|R|+|S|$.

## Expansion

Under negative feedback, a cluster entering $S$ slows the next cluster when it reaches $R$, so clustering is maintained only through interaction between clusters. This pushes them apart to spacing $|R|+|S|$, which selects about $M$ evenly spaced clusters, where $M=\lfloor(|R|+|S|)^{-1}\rfloor$.

## Sources

- Todd Young, Bastien Fernandez, Richard Buckalew, Gregory Moses and Erik Boczko, "Clustering in Cell Cycle Dynamics with General Response/Signaling Feedback", arXiv:1111.6818 (2011), Proposition 4.2, <https://doi.org/10.48550/arXiv.1111.6818>.
