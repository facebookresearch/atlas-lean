# Large gaps never shrink under positive feedback

This page concerns responsive/signaling (RS) feedback models of the cell cycle with positive feedback. It asks how the width of a wide gap between two adjacent cells changes in time.

**Setting.** Represent the cell cycle as the circle $[0,1)$ with $1\equiv0$, traversed in the direction of increasing phase. Cell $i$ of a culture of $n$ cells has phase $x_i$, and

$$\frac{dx_i}{dt}=1+a(x_i,\bar x),$$

where $\bar x$ is the state of all cells. This is a **responsive/signaling (RS) feedback system** if:

- (H1) a responsive interval $R=[r,1)$ directly precedes a signaling interval $S=[0,s)$, with $0<s<r<1$;
- (H2) $a(x_i,\bar x)=0$ unless $x_i\in R$ and some cell lies in $S$;
- (H3) $0<v_{\min}\le1+a\le v_{\max}$ for constants $v_{\min}$ and $v_{\max}$ and all $x_i$ and $\bar x$;
- (H4) the feedback is monotone, so adding a cell to $S$ increases $|a|$ on $R$;
- (H5) $a$ is smooth in the interiors of $R$ and $S$, with one-sided derivatives at their boundaries.

Here $|R|=1-r$ and $|S|=s$ are the lengths of $R$ and $S$. The feedback is *positive* if $a>0$ on $R$ whenever $S$ is occupied (cells in S phase accelerate cells late in G1).

The *gap* between two adjacent cells at $x_{i-1}$ and $x_i$ is the open arc from $x_{i-1}$ to $x_i$, in the direction of the flow, that contains no cells. Its width is $w_i=x_i-x_{i-1}$, measured along the flow.

**Proposition.** Consider an RS system with positive feedback. A gap of width at least $|R|+|S|$ never shrinks: if the gap between two adjacent cells has width at least $|R|+|S|$ at some time, its width never decreases afterwards.

## Depends on

None.

## Proof depends on

None.

## Sources

- Todd Young, Bastien Fernandez, Richard Buckalew, Gregory Moses and Erik Boczko, "Clustering in Cell Cycle Dynamics with General Response/Signaling Feedback", *Journal of Theoretical Biology* 292 (2012), 103–115, Definition 1.1 (RS-feedback system, (H1)–(H5)), Proposition 3.1, <https://doi.org/10.1016/j.jtbi.2011.10.002>. Preprint version: arXiv:1111.6818 (2011), <https://doi.org/10.48550/arXiv.1111.6818>.
