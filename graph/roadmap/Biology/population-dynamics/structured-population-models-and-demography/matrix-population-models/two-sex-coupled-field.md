# Eight coupled equations of the two-sex Wolbachia model

The real state is
$(A_u,A_w,F_u,F_w,F_{pu},F_{pw},M_u,M_w)$: aquatic stages, unmated females, fertile mated
females and males, each uninfected then infected. Set $c=1-(A_u+A_w)/K_a$ and
$m=M_u/(M_u+M_w)$. The model uses positive male totals; division by zero gives zero in the
extension to all real states. The derivatives in this order are

$$
\begin{aligned}
 &c(\phi_u F_{pu}+(1-v_w)\phi_w F_{pw})-(\mu_a+\psi)A_u,\quad
 c v_w\phi_w F_{pw}-(\mu_a+\psi)A_w,\\
 &b_f\psi A_u-(\sigma+\mu_{fu})F_u,\quad b_f\psi A_w-(\sigma+\mu_{fw})F_w,\\
 &\sigma m F_u-\mu_{fu}F_{pu},\quad \sigma F_w-\mu_{fw}F_{pw},\\
 &(1-b_f)\psi A_u-\mu_{mu}M_u,\quad (1-b_f)\psi A_w-\mu_{mw}M_w.
\end{aligned}
$$

## Sources

- [Z. Qu, L. Xue and J. M. Hyman, *Modeling the transmission of Wolbachia in mosquitoes for controlling mosquito-borne diseases*, arXiv (2017) (Eqs. 2.1 and 2.2a–h)](<https://arxiv.org/abs/1708.03025v1>).
