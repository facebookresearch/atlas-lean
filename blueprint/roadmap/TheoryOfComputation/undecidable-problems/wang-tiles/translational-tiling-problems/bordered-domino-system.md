# Bordered domino systems

A *bordered domino system* $\mathcal D = (S,H,V,R,L,U,B)$ consists of a finite set $S$ of tiles; horizontal and vertical matching relations $H,V \subseteq S \times S$; and subsets $R,L,U,B \subseteq S$ allowed on the right, left, top, and bottom borders, respectively. The relations are ordered: $H$ lists pairs from left to right, and $V$ lists pairs from bottom to top.

A solution consists of a width $w \ge 1$, a height $h \ge 1$, and an assignment $\tau : \{0,\ldots,w-1\} \times \{0,\ldots,h-1\} \to S$. Every pair of horizontally adjacent tiles $(\tau(i,j),\tau(i+1,j))$ belongs to $H$, and every pair of vertically adjacent tiles $(\tau(i,j),\tau(i,j+1))$ belongs to $V$, with both indices in the rectangle. At the sides,

$$
\begin{aligned}
\tau(0,j) &\in L, & \tau(w-1,j) &\in R && (0 \le j < h),\\
\tau(i,0) &\in B, & \tau(i,h-1) &\in U && (0 \le i < w).
\end{aligned}
$$

A tile in a corner must meet both of its side conditions. Neither dimension is part of the instance.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. Lutz, D. Walther and F. Wolter, “Conservative Extensions in Expressive Description Logics”, *Proceedings of IJCAI 2007*, pp. 453–458, [proceedings PDF](https://www.ijcai.org/Proceedings/07/Papers/071.pdf). §4, Definition 16, pp. 457–458 (tiles, ordered matching relations, and the four border conditions).
