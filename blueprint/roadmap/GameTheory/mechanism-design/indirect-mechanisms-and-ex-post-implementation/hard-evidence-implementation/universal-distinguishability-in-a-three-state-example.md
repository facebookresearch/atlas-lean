# Universal distinguishability in a three-state example

Let $\Theta = \{\theta_1, \theta_2, \theta_3\}$, $n = 3$, with hard evidence $E^\ell_1(\theta_1) = \{x, y\}$, $E^\ell_1(\theta_2) = \{x\}$, $E^\ell_1(\theta_3) = \{y\}$, $E^\ell_2(\theta_1) = \{x, y\}$, $E^\ell_2(\theta_2) = \{y\}$, $E^\ell_2(\theta_3) = \{x\}$ and $E^\ell_3 \equiv \{z\}$. This evidence structure satisfies [universal distinguishability](universal-distinguishability-makes-every-non-satiating-social-choice-function-implementable.md), so every social choice function satisfying no veto power and non-satiation is implementable.

## Proof sketch

$E^\ell(\theta_1) = \{(x,x,z), (x,y,z), (y,x,z), (y,y,z)\}$, $E^\ell(\theta_2) = \{(x,y,z)\}$ and $E^\ell(\theta_3) = \{(y,x,z)\}$. No union of the evidence sets of states other than $\theta_1$ contains $(x,x,z)$, and for $\theta_2$ and $\theta_3$ every union of the others' evidence sets either misses their single profile or contains $(x,x,z)$, so each state is distinguishable from the rest.

## Depends on

- [Universal distinguishability makes every non-satiating social choice function implementable](universal-distinguishability-makes-every-non-satiating-social-choice-function-implementable.md)

## Proof depends on

None.

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 5.2, Example 9 (p. 347).
