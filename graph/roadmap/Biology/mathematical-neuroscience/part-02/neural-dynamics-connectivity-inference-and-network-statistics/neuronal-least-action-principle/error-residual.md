# Error residual

For a voltage path $u$, a time $t$ and a network neuron $i$, the value
$\bar e_i - \rho'(u_i(t))\,(W_{\mathrm{net}}^{\mathsf T} \bar e)_i - \beta\,\bar e^*_i$. Here
$\bar e_k = u_k(t) - (W_{\mathrm{in}}\,\rho(u_{\mathrm{in}}(t)))_k - (W_{\mathrm{net}}\,\rho(u(t)))_k$;
$\bar e^*_i = u^*_i(t) - u_i(t)$ if $i \in O$ and $0$ otherwise; and $\rho'$ is the derivative of
the transfer function in its voltage argument (not a time derivative; $0$ where it does not exist).
