# Bounded-thrust dynamics at constant exhaust speed

Let $r,v\in\mathbb R^3$ be the position and velocity of a spacecraft and $m>0$ its mass.
Let $g(r)$ be the gravitational acceleration at $r$. Fix the exhaust speed $c>0$ and the
maximum thrust $T_{\max}>0$. The controls are the thrust magnitude $T\in[0,T_{\max}]$
and a direction $u\in\mathbb R^3$ with $\|u\|=1$.

With thrust acceleration of magnitude $\Gamma=T/m$, the state equations are

$$
\dot r=v,\qquad \dot v=g(r)+\Gamma u,\qquad \dot m=-\frac{T}{c}.
$$

## Sources

- J. M. Longuski, J. J. Guzman and J. E. Prussing, [*Optimal Control with Aerospace Applications*](https://prussing.ae.illinois.edu/ae508/lgp_chapter10.pdf), Microcosm Press and Springer, 2014, author's chapter 10 PDF, §10.2, p. 189, (10.1)–(10.2) and the relation $T=bc$ for mass flow rate $b$; §10.4, pp. 191–192, (10.5), (10.10)–(10.13); §10.5.1, pp. 193–194, thrust bounds and (10.29).
- L. Mascolo and L. Casalino, [*Optimal Escape from Sun-Earth and Earth-Moon L2 with Electric Propulsion*](https://iris.polito.it/retrieve/handle/11583/2960420/575291), Aerospace 9 (2022), article 186, §2, p. 3, (3), for the mass equation in terms of thrust and constant exhaust speed.
- J. J. Guzmán, L. M. Mailhe, C. Schiff, S. P. Hughes and D. C. Folta, [*Primer Vector Optimization: Survey of Theory, New Analysis and Applications*](https://ntrs.nasa.gov/api/citations/20030032208/downloads/20030032208.pdf), 53rd International Astronautical Congress, 2002, IAC-02-A.6.09, pp. 2–3, (1)–(2), (8)–(9) and (12a)–(13a).
