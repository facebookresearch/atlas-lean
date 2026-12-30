# Parameters of the vector-bias bed-net malaria model

Fixed parameters of the malaria model. Human and mosquito recruitment rates are
$\Lambda_h,\Lambda_v$. The human rates are natural mortality $\mu$, disease mortality $\alpha$
and recovery $\delta$. The transmission factor to humans is $p_1$. Mosquitoes bite infectious
and susceptible humans with probabilities $p$ and $q$, with $0\lt q\le p\le 1$. Bed-net use
$b\in[0,1]$ modifies the biting rate between $\beta_{\max}$ and $\beta_{\min}$ and adds
$b\eta_{\rm bn}$ to natural mosquito mortality $\eta_{\rm nat}$. All rates and $p_1$ are
positive. The positive transmission factor to mosquitoes $p_2$ is supplied separately.

## Sources

- [B. Buonomo, *Analysis of a malaria model with mosquito host choice and bed-net control* (2013, §2, (1)–(2)) (not read; unverified)](<https://arxiv.org/abs/1311.3209>).
