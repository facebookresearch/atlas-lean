# Evidence monotonicity with a correspondence of evidence profiles

In the [environment with evidence](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md), a social choice function $f$ is [evidence-monotonic](../implementation-with-evidence/evidence-monotonicity.md) if and only if there is a nonempty-valued correspondence $e^{**} : \Theta \rightrightarrows E$ such that (1) $e^{**}(\theta) \subseteq E^\ell(\theta, f(\theta))$ for every $\theta$, and (2) for all $\theta$, $\theta'$ and $e \in e^{**}(\theta)$, if

$$\forall i, b, e'_i : \big[U_i(f(\theta), e_i, \theta) \ge U_i(b, e'_i, \theta) \implies U_i(f(\theta), e_i, \theta') \ge U_i(b, e'_i, \theta')\big],$$

then $f(\theta) = f(\theta')$ and $e \in e^{**}(\theta')$.

## Proof sketch

*If*: any selection from $e^{**}$ verifies evidence monotonicity. *Only if*: fix $e^*$ verifying evidence monotonicity, write $\theta R \theta'$ when the hypothesis of its part (ii) holds for $(\theta, \theta')$, a reflexive relation, and set $e^{**}(\theta') = \{e^*(\theta) : \theta R \theta'\}$. If $e = e^*(\theta) \in e^{**}(\theta')$, evidence monotonicity gives $f(\theta) = f(\theta')$, and taking $a = f(\theta)$ and $e'_i = e^*_i(\theta')$ in the hypothesis shows $e \in E^\ell(\theta', f(\theta'))$, which is (1). For (2), let $e = e^*(\theta'') \in e^{**}(\theta)$, so $\theta'' R \theta$ and $f(\theta'') = f(\theta)$, and assume the displayed hypothesis for $(\theta, \theta')$ and $e$. Chaining the two implications gives $\theta'' R \theta'$; hence $f(\theta'') = f(\theta')$, so $f(\theta) = f(\theta')$, and $e \in e^{**}(\theta')$ by construction.

## Depends on

- [Mechanisms with evidence and Nash implementation](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md)
- [Evidence monotonicity](../implementation-with-evidence/evidence-monotonicity.md)

## Proof depends on

None.

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Appendix, Lemma 1 and its proof (pp. 350–351).
