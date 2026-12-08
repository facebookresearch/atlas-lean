# Canonical symplectic structure on a cotangent bundle

Every cotangent bundle $T^*Q$ carries an intrinsic tautological one-form whose negative exterior derivative is a canonical exact symplectic form, and every diffeomorphism of the base lifts to an exact symplectomorphism.

Let $Q$ be a smooth manifold of dimension $n \ge 1$, with bundle projection $\pi : T^*Q \to Q$.

1. The **tautological (Liouville) $1$-form** $\lambda_{\mathrm{can}} \in \Omega^1(T^*Q)$ is defined at each covector $a \in T_q^* Q$ and tangent vector $v \in T_a(T^*Q)$ by

    $$
    (\lambda_{\mathrm{can}})_a(v) = a\bigl(d\pi_a(v)\bigr).
    $$

    In canonical coordinates $(q^1, \dots, q^n, p_1, \dots, p_n)$ induced by a chart on $Q$, $\lambda_{\mathrm{can}} = \sum_{i=1}^n p_i\,dq^i$.

2. The **canonical symplectic form** on $T^*Q$ is $\omega_{\mathrm{can}} = -d\lambda_{\mathrm{can}}$, which in canonical coordinates reads

    $$
    \omega_{\mathrm{can}} = \sum_{i=1}^n dq^i \wedge dp_i.
    $$

    (The opposite sign $+d\lambda_{\mathrm{can}} = \sum_i dp_i \wedge dq^i$ also appears in the literature and is related by the fiberwise negation $(q, p) \mapsto (q, -p)$.)

3. Any diffeomorphism $f : Q_1 \to Q_2$ induces the **cotangent lift** $f_\# = (df^{-1})^* : T^*Q_1 \to T^*Q_2$, which satisfies $f_\#^* \lambda_{\mathrm{can}, Q_2} = \lambda_{\mathrm{can}, Q_1}$ and is therefore a symplectomorphism.

## Depends on

- [Symplectic manifold and symplectomorphism](symplectic-manifold-and-symplectomorphism.md)
- [Smooth one-forms](../../weinstein-conjecture/one-form.md)
- [Exterior derivative of a one-form](../../weinstein-conjecture/is-exterior-derivative.md)

## Proof depends on

- [Symplectic manifold and symplectomorphism](symplectic-manifold-and-symplectomorphism.md)
- [Exterior derivative of a one-form](../../weinstein-conjecture/is-exterior-derivative.md)

## Sources

- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §3.2 (Cotangent bundles and the canonical symplectic form).
- A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764, Springer, 2001, [doi:10.1007/978-3-540-45330-7](https://doi.org/10.1007/978-3-540-45330-7), §2.1–2.3 (Tautological $1$-form, canonical symplectic form $\omega_{\mathrm{can}} = -d\lambda_{\mathrm{can}}$, and cotangent lifts).
