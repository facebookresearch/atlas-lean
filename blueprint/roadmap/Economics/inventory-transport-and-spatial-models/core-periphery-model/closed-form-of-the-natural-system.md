# Closed form of the natural system and the number of its steady states

Fix natural parameters $\phi \in (0, 1)$, $x \in (0, 1)$ and $\theta \in (0, 1)$. Put $F = (x + \phi^2)/(1 + x)$ and, for $s \in (0, 1)$,

$$A = s\phi + (1 - s)F, \quad B = (1 - s)\phi + sF, \quad C = s + (1 - s)\phi, \quad E = s\phi + (1 - s),$$

$$Q(s) = \ln\frac{A}{B} + \theta\ln\frac{C}{E}.$$

**Theorem.**

1. $Q$ is differentiable, $Q'(s) = N(s)/(ABCE)$ with $N = \theta(1 - \phi^2)AB - (F^2 - \phi^2)CE$, and $N(s) = a(s - 1/2)^2 + c$, where

    $$a = (1 - \phi)(F - \phi)\bigl[(F + \phi)(1 - \phi) - \theta(1 + \phi)(F - \phi)\bigr], \qquad c = \tfrac14(1 + \phi)(F + \phi)\bigl[\theta(1 - \phi)(F + \phi) - (F - \phi)(1 + \phi)\bigr].$$

    $N$ is not the zero polynomial.

2. $Q(1 - s) = -Q(s)$ and $Q(1/2) = 0$, and $Q$ has at most three zeros in $(0, 1)$.

**Proof.** (1) $A + B = \phi + F$ and $C + E = 1 + \phi$, so

$$Q' = \frac{\phi - F}{A} - \frac{F - \phi}{B} + \theta\Bigl(\frac{1 - \phi}{C} + \frac{1 - \phi}{E}\Bigr) = \frac{(\phi - F)(\phi + F)CE + \theta(1 - \phi)(1 + \phi)AB}{ABCE} = \frac{N}{ABCE}.$$

Since $A(1 - s) = B(s)$ and $C(1 - s) = E(s)$, the quadratics $AB$ and $CE$ are symmetric about $s = 1/2$, with leading coefficients $-(F - \phi)^2$ and $-(1 - \phi)^2$. Hence $N(s) = a(s - 1/2)^2 + c$ with $a = -\theta(1 - \phi^2)(F - \phi)^2 + (F^2 - \phi^2)(1 - \phi)^2$ and

$$c = N(1/2) = \theta(1 - \phi^2)(\phi + F)^2/4 - (F^2 - \phi^2)(1 + \phi)^2/4;$$

factoring gives the displayed forms.

Suppose $a = c = 0$. If $F = \phi$, then $c = \theta(1 - \phi^2)\phi^2 > 0$, a contradiction. If $F \ne \phi$, then $(F + \phi)(1 - \phi) = \theta(1 + \phi)(F - \phi)$ and $\theta(1 - \phi)(F + \phi) = (F - \phi)(1 + \phi)$. Multiplying and dividing by $\theta > 0$ gives $(F + \phi)(1 - \phi) = \pm(F - \phi)(1 + \phi)$, that is $F = 1$ or $F = \phi^2$. Then the first equation gives $\theta = 1$ or $\theta = -1$, both excluded.

(2) Interchanging $s$ and $1 - s$ interchanges $A$ with $B$ and $C$ with $E$, so $Q(1 - s) = -Q(s)$, and $Q(1/2) = 0$. $N$ is a nonzero polynomial of degree at most two, so $Q'$ has at most two zeros in $(0, 1)$. If $Q$ had four zeros, the mean value theorem (Rolle) would give three zeros of $Q'$ between them.

## Depends on

- [The natural state space of the core–periphery model](natural-state-space.md)

## Proof depends on

- [The natural state space of the core–periphery model](natural-state-space.md)
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- F. Robert-Nicoud, "The structure of simple ‘New Economic Geography’ models (or, On identical twins)", *Journal of Economic Geography* 5(2):201–234, 2005, <https://doi.org/10.1093/jnlecg/lbh037>: Section 3 (the footloose-entrepreneur model, its system (31) and the reduction (35) to (26), pp. 217–219) and Lemma 4 with its proof in Appendix 1, pp. 232–233: the explicit solution (57), with the source's collection $F$, and the derivative (58), whose "numerator ... is a second-order polynomial in $\lambda$". **Derived:** this page solves (26) itself in the natural parameters, with $s$ playing the role of the footloose-entrepreneur $\lambda$. It therefore needs neither the footloose-entrepreneur model nor Proposition 2. The symmetric form of $N$ and the check that $N$ is not the zero polynomial when $0 < \theta < 1$ are this page's. Read in the published version.
