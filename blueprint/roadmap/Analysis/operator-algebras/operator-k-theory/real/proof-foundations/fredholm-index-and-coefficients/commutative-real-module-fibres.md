# Fibres of a real Hilbert module over continuous functions

Let X be a nonempty compact Hausdorff space and E a complete real Hilbert C(X,R)-module. For x∈X let I_x={f:f(x)=0}. The fibre E_x=E/closure(E I_x) is a complete real Hilbert space with ⟨xi_x,eta_x⟩=⟨xi,eta⟩(x), and ||xi_x||²=⟨xi,xi⟩(x). This norm equals the Banach quotient norm.

## Proof sketch

The lower bound on the quotient norm follows by evaluation. For the upper bound choose a continuous cutoff h with h(x)=1 supported where ⟨xi,xi⟩ is at most its value at x plus epsilon. Then xi−xi h lies in E I_x and ||xi h||² has that upper bound. The quotient norm therefore equals the displayed pairing norm; its kernel is exactly closure(E I_x) and completeness follows from the Banach quotient. The cutoff exists by compact Hausdorff normality.

## Depends on

- [Real Hilbert C*-modules](../../real-hilbert-cstar-module.md)

## Sources

- Bruce Blackadar, K-Theory for Operator Algebras, second edition, MSRI Publications 5, Cambridge University Press, 1998; slightly corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/book6.pdf), §13.1 Hilbert-module pairing and norm formulas used in the explicit quotient deduction.
- Max Karoubi, K-Theory: An Introduction, Grundlehren der mathematischen Wissenschaften226, Springer,1978, DOI10.1007/978-3-540-79890-3; scan of the published monograph — [source edition](https://web.ma.utexas.edu/users/abhishek/files/k-theory/karoubi.pdf), I.6.18–I.6.20 section modules and scalar restriction.
