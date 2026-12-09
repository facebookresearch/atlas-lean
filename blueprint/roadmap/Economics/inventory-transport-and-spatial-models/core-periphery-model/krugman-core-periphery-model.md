# Krugman's core–periphery model

Fix $0<\mu<1$, $\sigma>1$, an iceberg trade factor $T>1$ and a migration speed $\gamma>0$. This is a two-region reduced-form model. For a skilled-worker share $\lambda\in[0,1]$ in region 1, the regional skilled populations are $(\mu\lambda,\mu(1-\lambda))$ and the unskilled populations are $(L_U/2,L_U/2)$.

- **Preferences.** For $C_A,C_M\ge0$, utility is $C_A^{1-\mu}C_M^\mu$. Write $\rho=1-1/\sigma$. For $n\ge0$ and a profile $c$ nonnegative on $[0,n]$ with $c^\rho$ Lebesgue-integrable there, composite consumption is $(\int_0^n c(i)^\rho\,di)^{1/\rho}$. All powers are real. Integrability is a formal domain convention: the interval integral uses $(0,n]$, which differs from $[0,n]$ only by a null endpoint.
- **Technology.** Skilled and unskilled labour are $L=\mu$ and $L_U=1-\mu$, so $L_U/L=(1-\mu)/\mu$. Agricultural output equals labour input $l$ for $l\ge0$; both regional wages and both prices for agriculture are one, and its trade factor is one. For $w>0$ and $x\ge0$, manufacturing costs $w(F+rx)$ in numeraire units, with $F=\mu/\sigma$ and $r=1-1/\sigma$. The normalized mass of varieties is $n^w=1$.
- **Instantaneous equilibrium.** At a share $\lambda\in[0,1]$, a tuple of incomes $Y_1,Y_2$, price indices $G_1,G_2$ and skilled wages $w_1,w_2$ is an instantaneous equilibrium if and only if both indices and both wages are positive and all six equations below hold. This specifies the equations; it neither selects a solution nor derives the equations from firms’ decisions.

    $$Y_1 = \mu\lambda w_1 + \tfrac{1-\mu}{2}, \qquad Y_2 = \mu(1 - \lambda)w_2 + \tfrac{1-\mu}{2},$$

    $$G_1^{1-\sigma} = \lambda w_1^{1-\sigma} + (1 - \lambda)(Tw_2)^{1-\sigma}, \qquad G_2^{1-\sigma} = \lambda(Tw_1)^{1-\sigma} + (1 - \lambda)w_2^{1-\sigma},$$

    $$w_1^{\sigma} = Y_1G_1^{\sigma-1} + T^{1-\sigma}Y_2G_2^{\sigma-1}, \qquad w_2^{\sigma} = T^{1-\sigma}Y_1G_1^{\sigma-1} + Y_2G_2^{\sigma-1}.$$

- **Long-run equilibrium.** For $w,G>0$ the real skilled wage is $v=wG^{-\mu}$. At an instantaneous equilibrium the migration rate is $\dot\lambda=\gamma\lambda(1-\lambda)(v_1-v_2)$. A steady state is exactly an instantaneous equilibrium with zero migration. The set $\mathcal L_0$ consists of those $\lambda\in[0,1]$ for which there exists an instantaneous equilibrium with $v_1=v_2$.

## Sources

- F. Robert-Nicoud, "The structure of simple ‘New Economic Geography’ models (or, On identical twins)", *Journal of Economic Geography* 5(2):201–234, 2005, <https://doi.org/10.1093/jnlecg/lbh037>: Section 2.1 (the common structure and preferences (1)), Section 2.2 (the cost function (2)), Section 2.3 (normalizations), Section 2.4 (the instantaneous equilibrium system (11)) and Section 2.5 (real wages (12), the law of motion (14), long-run equilibria and the set (15)). (Read in the published version.)
