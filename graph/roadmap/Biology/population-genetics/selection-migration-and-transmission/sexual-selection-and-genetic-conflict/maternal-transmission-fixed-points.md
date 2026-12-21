# Fixed points and frequency change under maternal transmission

Let $F$ be the maternal-transmission map with $w_I,w_U>0$ and
$0\le\mu<1$. Write $A=(1-\mu)w_I$ and $B=w_I-w_U$. The change in
female infection frequency in one generation is

$$
F(c)-c=\frac{c(A-w_U-Bc)}{w_U+Bc}\qquad (0\le c\le 1).
$$

Zero is always fixed. For $0<c\le 1$ the possibilities are as follows.

- If $\mu>0$ and $A>w_U$, the only positive fixed point is
  $c_*=(A-w_U)/B\in(0,1)$. The change is positive below $c_*$ and
  negative above it.
- If $\mu>0$ and $A\le w_U$, then $F(c)<c$, including when $A=w_U$.
  The factor $A-w_U-Bc$ is nonpositive at zero, strictly negative
  throughout $(0,1]$ and equal to $-\mu w_I$ at one.
- If $\mu=0$, the change is $Bc(1-c)/(w_U+Bc)$. One is fixed.
  On $(0,1)$ the change is positive for $w_I>w_U$, negative for
  $w_I<w_U$ and zero for $w_I=w_U$.

## Depends on

- [Female infection frequency under maternal transmission](maternal-transmission-map.md)

## Proof depends on

- [Frequency bounds and endpoints under maternal transmission](maternal-transmission-bounds.md)

## Sources

- The [maternal-transmission model](maternal-transmission-map.md) defines
  the update rule. The fixed points and signs of the change are derived here.
