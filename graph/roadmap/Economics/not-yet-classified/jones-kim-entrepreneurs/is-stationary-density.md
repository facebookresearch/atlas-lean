# Stationary density of entrepreneurial human capital

In the model of entrepreneurs with
geometric Brownian productivity, take a constant effort $e$ and write $\mu = \varphi e$. Creative
destruction passes the human capital to the successor, and exogenous destruction replaces the
entrepreneur by one with the minimum human capital $x_0$, which is also a reflecting barrier. A
*stationary density* of human capital is a nonnegative function $f$ on $(x_0, \infty)$ that is
twice continuously differentiable there, is integrable with total mass $1$, satisfies the
stationary forward equation

$$0 = -\bar\delta f(x) - \frac{d}{dx}\bigl[\mu x f(x)\bigr]
  + \frac12 \frac{d^2}{dx^2}\bigl[\sigma^2 x^2 f(x)\bigr] \qquad (x > x_0),$$

and whose probability flux $J(x) = \mu x f(x) - \tfrac12 \frac{d}{dx}[\sigma^2 x^2 f(x)]$ tends
to $\bar\delta$ as $x \to x_0^+$.

## Sources

- introduced here, for the stationary distribution of C. I. Jones and J. Kim, "A Schumpeterian Model of Top Income Inequality", *Journal of Political Economy* 126(5) (2018), 1785–1826 (read in the published article as posted by C. I. Jones), Section IV.B, (15) (p. 1800), which is stated there as the limit of the solution of the forward equation (14), without the flux condition at $x_0$.
