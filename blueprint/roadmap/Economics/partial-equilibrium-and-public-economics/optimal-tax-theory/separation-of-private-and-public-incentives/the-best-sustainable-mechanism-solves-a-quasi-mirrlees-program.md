# The best sustainable mechanism solves a quasi-Mirrlees program

Under Assumptions 1–3, let $(c, l, K, x)$ be the allocation and rents of a best sustainable mechanism, so that it solves the program of
[the best sustainable mechanism solves the direct-mechanism program](../sustaining-mechanisms-without-replacement/the-best-sustainable-mechanism-solves-the-direct-mechanism-program.md), and let $C_t = \int c_t\,dG^t$ and $L_t = \int l_t\,dG^t$. The
*quasi-Mirrlees program* for the sequence $(C_t, L_t)_t$ is to maximize the citizens' ex ante expected utility

$$\mathbb{E}\big[\sum_t \beta^t u(c'_t(\theta^{i,t}), l'_t(\theta^{i,t}) \mid \theta^i_t)\big]$$

over consumption and labour functions $(c'_t, l'_t)_t$ that satisfy the incentive condition 2 of that page and

$$\int c'_t\,dG^t \le C_t, \qquad \int l'_t\,dG^t \ge L_t \qquad \text{for every } t.$$

Then $(c, l)$ solves the quasi-Mirrlees program for $(C_t, L_t)_t$.

## Proof

$(c, l)$ satisfies the constraints. Suppose $(c', l')$ satisfies them and gives higher ex ante utility, and let $C'_t = \int c'_t\,dG^t \le C_t$ and $L'_t = \int l'_t\,dG^t \ge L_t$.
Keep the capital stocks $K_t$ and set $x'_t = F(K_t, L'_t) - C'_t - K_{t+1}$. Since $F$ is increasing in $L$ (Assumption 2),

$$\Delta_t = x'_t - x_t = F(K_t, L'_t) - F(K_t, L_t) + (C_t - C'_t) \ge 0$$

and $F(K_t, L'_t) - F(K_t, L_t) \le \Delta_t$. So $(c', l', K, x')$ satisfies the resource condition with $x'_t \ge x_t \ge 0$, and the incentive condition by assumption. For sustainability:
$v$ is concave and increasing (Assumption 3), and $x_t \le F(K_t, L_t)$ because $C_t, K_{t+1} \ge 0$, so

$$v(x_t + \Delta_t) - v(x_t) \ge v(F(K_t, L_t) + \Delta_t) - v(F(K_t, L_t)) \ge v(F(K_t, L'_t)) - v(F(K_t, L_t)),$$

and $v(x'_{t+s}) \ge v(x_{t+s})$ for $s \ge 1$. Adding to the sustainability inequality of $(c, l, K, x)$ gives
$\sum_{s \ge 0} \delta^s v(x'_{t+s}) \ge v(F(K_t, L'_t))$ for every $t$. Hence $(c', l', K, x')$ satisfies the three conditions and gives the citizens higher ex ante utility, contradicting the
optimality of $(c, l, K, x)$.

## Depends on

- [The best sustainable mechanism solves the direct-mechanism program](../sustaining-mechanisms-without-replacement/the-best-sustainable-mechanism-solves-the-direct-mechanism-program.md)
- [The dynamic Mirrlees economy](../dynamic-mirrlees-taxation-under-political-economy/dynamic-mirrlees-economy.md)

## Proof depends on

- [The best sustainable mechanism solves the direct-mechanism program](../sustaining-mechanisms-without-replacement/the-best-sustainable-mechanism-solves-the-direct-mechanism-program.md)

## Sources

- Daron Acemoglu, Mikhail Golosov and Aleh Tsyvinski, "Dynamic Mirrlees Taxation under Political Economy Constraints", *The Review of Economic Studies* 77(3) (volume dated 2010; first published online December 2009), 841–881, <https://doi.org/10.1111/j.1467-937X.2009.00587.x>, Section 3.3, the quasi-Mirrlees program (17)–(19) and Theorem 3 (separation of private and public incentives) with its proof
  ("expressing (11) as $x_t = F(K_t, L_t) - C_t - K_{t+1}$"). The page imposes the incentive condition of the direct-mechanism program, which
  contains the source's (12) and (13); the source's (17) lists (12). The page's proof checks the politician's sustainability constraint after
  the change in aggregates using the concavity of $v$.
