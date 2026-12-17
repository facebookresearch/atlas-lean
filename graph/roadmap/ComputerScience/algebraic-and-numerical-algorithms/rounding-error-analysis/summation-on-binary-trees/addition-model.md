# Relative-error model for a rounded addition

Fix a unit roundoff $0<u<1$. The standard relative-error model for an addition with floating-point operands $a,b$ is the following condition on the computed value $\operatorname{fl}(a+b)$: there is a real number $\delta$, specific to this addition, such that

$$
\operatorname{fl}(a+b)=(a+b)(1+\delta),\qquad |\delta|\le u.
$$

Here $a+b$ on the right is the exact sum of the two operand values. In the round-to-nearest setting, the inputs are stored exactly and the analysis assumes neither overflow nor underflow occurs. When the model is used for a sequence of additions, it is imposed on each addition of the **computed** operands. It makes no assumption of independence or zero mean.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Hallman and I. C. F. Ipsen, [*Precision-aware deterministic and probabilistic error bounds for floating point summation*](https://doi.org/10.1007/s00211-023-01370-y), *Numerische Mathematik* **155** (2023), 83–119; [arXiv:2203.15928v1](https://arxiv.org/abs/2203.15928v1), §1.2, equation (1.1), specialized to addition. Equation (1.2) is a separate probabilistic assumption.
