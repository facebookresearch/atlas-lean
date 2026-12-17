# Reliable activation systems implement feed-forward neural networks

**Setting.** A hard-wired feed-forward neural network has layers $\ell = 0, \dots, m$ with $c_\ell$ nodes, weight matrices $W^\ell$, biases $\beta^\ell$ and a monotone continuous activation $\varphi : \mathbb R \to \mathbb R_{\ge 0}$ applied coordinatewise; on input $d$ its layer outputs are $a^0 = d$ and $a^\ell = \varphi(W^\ell a^{\ell-1} + \beta^\ell)$. Consider the layered ODE system

$$x^0_i(t) \equiv d_i \ \ (d \in \mathbb R^{c_0}_{\ge 0}), \qquad \frac{d}{dt}x^\ell_i = f^\ell_i\big(x^{\ell-1}(t), x^\ell_i(t)\big), \quad \ell = 1, \dots, m,$$

with $x^\ell \in \mathbb R^{c_\ell}_{\ge 0}$. The system *implements* the network if for every input $d$ and every nonnegative initial condition the unique solution satisfies $x^\ell(t) \to a^\ell(d)$ for all $\ell$.

For a parametrised scalar system $\dot x = f(y, x)$ with forcing $y$:

- it is *reliable* if there is a $C^1$ map $\mathfrak X$ with $x(t) \to \mathfrak X(y)$ from every $x(0) \ge 0$ (for the layered system, with $x$ collecting all coordinates);
- it has *$q$-polynomial decay* if for each compact set of $y$ there are $M, c > 0$ with $f(y, x) \le -c x^q$ for $x > M$;
- it is *exponentially feed-forward* if $y(t) \to \hat y$ exponentially fast implies $x(t) \to \hat x$ exponentially fast;
- it *converges from infinity in finite time* if for each $y$ there are a time $T(y)$ and a compact set $K(y)$, both independent of $x(0)$, such that all trajectories lie in $K(y)$ after time $T(y)$.

**Theorem.** Suppose each node equation $\dot x = f^\ell_i(y, x)$ is reliable, has $q$-polynomial decay for some $q > 1$, and is exponentially feed-forward. Then the whole layered system converges from infinity in finite time and is reliable. In particular, if each node's fixed point is $\mathfrak X^\ell_i(y) = \varphi\big((W^\ell y + \beta^\ell)_i\big)$, the system implements the network.

The source's Theorem 4.8 concludes more: that the system "converges from infinity in finite time and is exponentially reliable", where its Definition 4.7 calls a system exponentially reliable "if it is reliable and there is a $\lambda : \mathbb R^p_{>0} \to \mathbb R_{>0}$ such that $\vert x(t) - \mathfrak X(y)\vert \le \vert x(0) - \mathfrak X(y)\vert e^{-\lambda(y)t}$". The page states only the reliability part of that conclusion, because layered systems meeting the theorem's hypotheses need not satisfy this bound (an example is in the proof sketch), and no source proves the weaker form with a constant $C(y) \ge 1$ in front.

The source's Definition 4.7 takes one compact set for all inputs; with that reading the conclusion fails whenever the network's output is unbounded in its input, since every trajectory converges to the output.

## Proof sketch

Argue by induction on the layer. Layer $0$ is constant. If $x^{\ell-1}(t)$ converges exponentially to its limit, the exponential feed-forward property carries exponential convergence to $x^\ell_i$, and reliability fixes the limit as $\mathfrak X^\ell_i$ of the limiting input. Polynomial decay with $q > 1$ gives uniform entry into a compact set in finite time: comparison with $\dot u = -c u^q$ forces $u(t) \le 1$ once $t > ((q-1)c)^{-1}$, whatever $u(0)$. On that compact set the rates are uniform, and the convergence of each layer to its fixed point follows from the convergence of its input. A layer can amplify the error it receives from the previous one, so the source's constant-free exponential bound fails in general. For instance, take one node per layer, input $d = 1$, $\dot x^1 = 2d - x^1 - (x^1)^2$ and $\dot x^2 = 110\,x^1 - x^2 - (x^2)^2$. Each node equation $\dot x = ay - x - x^2$ is reliable with the $C^1$ fixed point $\mathfrak X(y) = (\sqrt{1 + 4ay} - 1)/2$, has $2$-polynomial decay, and is exponentially feed-forward (its linearization at $\mathfrak X(y)$ has rate at most $-1$); the joint limit is $(1, 10)$. From $x(0) = (0, 10)$, whose distance to the limit is $1$ in the max-, Euclidean and $\ell^1$ norms, a numerical integration gives $x^2(0.15) \approx 5.06$, an error of about $4.9 > 1 \ge e^{-0.15\lambda}$ for every $\lambda > 0$, which violates the bound of Definition 4.7.

## Sources

- David F. Anderson, Badal Joshi and Abhishek Deshpande, "On reaction network implementations of neural networks", *Journal of The Royal Society Interface* 18 (2021), rsif.2021.0031, <https://doi.org/10.1098/rsif.2021.0031>. Preprint version: arXiv:2010.13290 (2020), Section 4, Definitions 4.1, 4.5 and 4.7, Theorem 4.8, Proposition A.1 and Lemma A.2, <https://doi.org/10.48550/arXiv.2010.13290>.
