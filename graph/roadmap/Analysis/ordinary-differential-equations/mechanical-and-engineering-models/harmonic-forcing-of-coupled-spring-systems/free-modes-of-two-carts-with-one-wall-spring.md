# Free modes of two carts with one wall spring

A wall spring of stiffness $4$ is attached to a cart of mass $2$, which is connected by a spring of stiffness $2$ to a cart of mass $1$. Let $x=(x_1,x_2)^{\mathsf T}$ give their displacements in this order. With no damping or applied force the equation is $x''=Ax$, where

$$A=\begin{pmatrix}-3&1\\2&-2\end{pmatrix}.$$

The eigenvalues of $A$ are $-1$ and $-4$. There are two normal modes: one oscillates at angular frequency $1$ along $v_1=(1,2)^{\mathsf T}$, the other at angular frequency $2$ along $v_2=(1,-1)^{\mathsf T}$. The general displacement is

$$x(t)=v_1(a_1\cos t+b_1\sin t)+v_2(a_2\cos(2t)+b_2\sin(2t))$$

with arbitrary real $a_1,b_1,a_2,b_2$.

## Depends on

- [Harmonic forcing of a constant second-order system](harmonic-forcing-of-a-constant-second-order-system.md): the free system has zero forcing.
- [Response of one modal coordinate](../../../../Physics/classical-mechanics/particles-and-oscillations/modal-analysis-of-multi-degree-of-freedom-system/modal-coordinate.md): in each mode the displacement along the stated direction oscillates at one frequency.
- [Eigenvector of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md): $v_1$ and $v_2$ are the mode directions for the eigenvalues $-1$ and $-4$.

## Expansion

Attach the general-solution formula for a real second-order system with distinct negative eigenvalues used in Lebl, §3.6.1, Theorem 3.6.1, p. 154, to pass from these eigenpairs to all motions.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §3.6.2, Example 3.6.1 and Figure 3.13, pp. 154–155, through the discussion of the two normal modes in Figure 3.14.
