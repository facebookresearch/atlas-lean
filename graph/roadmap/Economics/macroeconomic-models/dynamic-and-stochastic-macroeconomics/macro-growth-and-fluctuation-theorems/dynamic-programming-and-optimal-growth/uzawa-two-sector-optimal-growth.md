# Uzawa two-sector optimal growth

In the two-sector model with separate consumption and investment technologies, if the consumption good is more capital intensive, the optimal path of capital accumulation exists, is unique, and converges monotonically to a unique optimal balanced capital-labor ratio.

**Setting.** Labor grows at rate $n\ge0$, capital depreciates at rate $\mu\ge0$ and the planner discounts at rate $\delta>0$. Per-worker outputs are $y_C=\ell_Cf_C(k_C)$ and $y_I=\ell_If_I(k_I)$, where $\ell_C+\ell_I=1$, $\ell_C,\ell_I\ge0$, $\ell_Ck_C+\ell_Ik_I=k$, and $f_C,f_I$ are strictly increasing, strictly concave, of class $C^2$, with Inada conditions. Capital per worker evolves as $\dot k=y_I-(n+\mu)k$, $k(0)=k_0>0$, and the planner maximizes $\int_0^\infty e^{-\delta t}y_C(t)\,dt$. For a wage-rental ratio $\omega>0$, let $k_C(\omega)$ and $k_I(\omega)$ be the cost-minimizing capital intensities, and assume the capital-intensity condition

$$
k_C(\omega)>k_I(\omega)\quad\text{for all }\omega>0.
$$

Assume $n+\mu>0$ and an interior diversified balanced point. At the wage-rental ratio $\omega^*$ solving $f_I'(k_I(\omega^*))=\delta+n+\mu$, it is the point $k^*\in(k_I(\omega^*),k_C(\omega^*))$ where $y_I=f_I(k_I)(k_C-k^*)/(k_C-k_I)=(n+\mu)k^*$; at these fixed factor prices investment output decreases with $k$.

**Theorem (Uzawa 1964).** Under the capital-intensity condition, $k^*$ is the unique optimal balanced ratio, and for every $k_0>0$ there is a unique optimal path; along it $k(t)$ is monotone and $k(t)\to k^*$ as $t\to\infty$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Apply the maximum principle with the shadow price $p$ of investment goods; static efficiency gives the intensities as functions of $\omega$, and $p$ determines $\omega$ through the Stolper-Samuelson relation.
- The capital-intensity condition makes the investment-goods supply increasing in $k$ at fixed $p$ in the Rybczynski sense and yields a phase diagram in $(k,p)$ with a unique rest point $(k^*,p^*)$.
- Show the rest point is a saddle with a monotone stable branch, specializing in one good when the shadow price leaves the diversification cone, and verify sufficiency via concavity and the transversality condition.

## Sources

- [Uzawa, Optimal growth in a two-sector model of capital accumulation, Review of Economic Studies 31 (1964)](https://ideas.repec.org/a/oup/restud/v31y1964i1p1-24..html)
