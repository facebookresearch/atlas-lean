# The dense CP adjoint formula is bounded in the quotient norm

On T=A tensor_C E with A unital, W(sum_i a_i tensor x_i)=sum_i Phi(a_i)x_i is well defined and satisfies||Wz||²≤||Phi(1)|| ||⟨z,z⟩_Phi||. It vanishes on N_Phi and extends uniquely to a bounded B-linear map W:F_Phi→E.

## Proof sketch

The algebraic formula is complex bilinear, so it descends to the algebraic tensor product. Complete positivity makes the enlarged Gram matrix for(1,a_i) positive. Replace its upper-left entry Phi(1) by c I_E with c=||Phi(1)||+epsilon. Evaluate this positive matrix on the module vector(−Wz/c,x_i). Its quadratic value is⟨z,z⟩−⟨Wz,Wz⟩/c, so||Wz||²≤c||⟨z,z⟩||. Let epsilon decrease to0, including Phi(1)=0. The bound kills the radical and gives the continuous extension because E is complete. Right B-linearity follows from that of every Phi(a).

## Depends on

- [The tensor form induced by a completely positive map](../cp-induced-module-tensor-form.md)
- [Completion of the completely positive correspondence](../cp-correspondence-completion.md)

## Proof depends on

- [A CP finite Gram matrix has nonnegative module quadratic value](cp-gram-vector-positivity.md)
- [Finite operator matrices act on Hilbert-module direct sums](finite-module-matrix-action.md)
- [Cauchy–Schwarz and the radical of the CP tensor form](cp-form-cauchy-schwarz-and-radical.md)

## Sources

- Bruce Blackadar, K-Theory for Operator Algebras, second edition, MSRI Publications 5, Cambridge University Press, 1998; slightly corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/book6.pdf), §13.7.2(c), the dense adjoint formula; Proposition13.1.3.
- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences 122, Springer, 2006; corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), §II.6.9 complete-positive enlarged Gram matrices.
