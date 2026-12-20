# Universal composition theorem

Use [UC emulation](uc-emulation.md). For protocols $\rho$ and $\phi$ with $\phi$ a sub-protocol of $\rho$, and a protocol $\pi$, write $\rho^{\phi \to \pi}$ for $\rho$ with every call to $\phi$
replaced by a call to $\pi$; for an ideal functionality $\mathcal{F}$, $\rho^{\mathcal{F} \to \pi}$ abbreviates the replacement of the ideal protocol for $\mathcal{F}$.

**Theorem (universal composition).** Let $\rho$, $\phi$ and $\pi$ be protocols such that $\phi$ is a sub-protocol of $\rho$ and $\pi$ UC-emulates $\phi$. Then $\rho^{\phi \to \pi}$ UC-emulates $\rho$.
In particular, if $\pi$ UC-realizes $\mathcal{F}$ then $\rho^{\mathcal{F} \to \pi}$ UC-emulates $\rho$, and if $\rho$ UC-realizes $\mathcal{G}$ then so does $\rho^{\mathcal{F} \to \pi}$.

This is the qualitative statement in Canetti's simplified presentation; in the general framework the theorem carries further conditions on how the protocols use their subroutines.

In the formulation of Rausch, Küsters and Chevalier (Theorem 1), the
hypotheses on the caller $\rho$ constrain its external writes: $\rho$ is
$(\pi,\phi,\xi)$-compliant, where $\xi$ limits the sender identities the
environment may claim when comparing $\pi$ with $\phi$. The hypotheses on
$\pi$ and $\phi$ require both protocols to expose their subroutines and to
respect session boundaries.

## Depends on

- [UC emulation](uc-emulation.md)
- [External writes in UC](uc-writes-sessions-and-compliance/uc-external-writes.md)
- [Protocol sessions in UC](uc-writes-sessions-and-compliance/uc-protocol-sessions.md)
- [Subroutine exposure in UC](uc-writes-sessions-and-compliance/uc-subroutine-exposure.md)
- [Caller compliance for universal composition](uc-writes-sessions-and-compliance/uc-caller-compliance.md)

## Expansion

- Specify the subroutine-respecting conditions on inputs and outputs across session boundaries, including calls from within a larger protocol.
- State the general replacement theorem with those conditions and the precise restrictions on the execution and on the identities the environment may use.

## Sources

- Daniel Rausch, Ralf Küsters and Céline Chevalier, [*Embedding the UC Model into the IITM Model*](https://publ.sec.uni-stuttgart.de/rauschkuesterschevalier-eurocrypt-2022.pdf), EUROCRYPT 2022, §2.1, pp. 8 to 9 of the authors' Stuttgart copy (identity bounds and the hypotheses of Theorem 1).

- R. Canetti, *Universally Composable Security: A Tutorial*, UC/EasyUC summer school, Boston University, 2025, <https://www.bu.edu/riscs/files/2025/08/Canetti.pdf>: the universal composition theorem and its quantitative version.
