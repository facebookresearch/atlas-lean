# Hamilton–Jacobi–Bellman equation of an entrepreneur

In the model of entrepreneurs with
geometric Brownian productivity, write $\Omega = 1 - \tau$. A function $V(x, t)$ of the human
capital $x > 0$ and the time $t$ solves the entrepreneur's Hamilton–Jacobi–Bellman equation if, at
every $x > 0$ and every $t$, the partial derivatives $V_x$, $V_{xx}$ and $V_t$ exist and

$$\rho V = \max_{0 \le e < \Omega} \Bigl[ \log \psi_t + \log x + \beta \log(\Omega - e)
  + \varphi e\, x V_x + \tfrac12 \sigma^2 x^2 V_{xx} + V_t
  + (\delta + \bar\delta)\bigl(V^w(t) - V\bigr) \Bigr],$$

the maximum being attained.

## Sources

- introduced here, for the Bellman equation of C. I. Jones and J. Kim, "A Schumpeterian Model of Top Income Inequality", *Journal of Political Economy* 126(5) (2018), 1785–1826 (read in the published article as posted by C. I. Jones), Section IV.A, (12) (p. 1799), which is stated there with the generator of the geometric Brownian motion (10) as its Itô terms.
