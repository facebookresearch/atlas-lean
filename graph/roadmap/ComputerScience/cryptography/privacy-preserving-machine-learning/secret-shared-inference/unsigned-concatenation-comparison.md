# Comparison and equality of unsigned concatenations

Let $h,r\ge 1$ be integer block widths. For integers $0\le x_H,y_H<2^h$ and $0\le x_L,y_L<2^r$, let $X=2^rx_H+x_L$ and $Y=2^ry_H+y_L$ be the unsigned concatenations, with the high block first. Write $[A]$ for the bit that is $1$ if $A$ holds and $0$ otherwise, and write $\oplus$ and $\wedge$ for XOR and AND. Then

$$([X<Y],\ [X=Y])=\bigl([x_H<y_H]\oplus([x_H=y_H]\wedge[x_L<y_L]),\ [x_H=y_H]\wedge[x_L=y_L]\bigr).$$

## Proof

If $x_H<y_H$, then $X\le 2^r(x_H+1)-1<2^ry_H\le Y$. If $x_H>y_H$, the same bound with the inputs exchanged gives $Y<X$. If $x_H=y_H$, both comparison and equality reduce to the corresponding relations on the low blocks. The two cases contributing to strict comparison are disjoint, so their indicator bits combine by XOR.

## Sources

- Deevashwer Rathee, Mayank Rathee, Nishant Kumar, Nishanth Chandran, Divya Gupta, Aseem Rastogi, and Rahul Sharma, “CrypTFlow2: Practical 2-Party Secure Inference,” ACM CCS, 2020. [Author-deposited version](https://arxiv.org/html/2010.06457v1), §3.1, Equation (1) for strict comparison and Algorithm 1, line 18, for equality.
