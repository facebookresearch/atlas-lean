# Frictional labor market with a matching function

A frictional labor market pairs unemployed workers and vacancies through a constant-returns matching function; market tightness fixes the job-finding and vacancy-filling rates, and free entry of vacancies closes the model.

**Setting.** Time is continuous, the labor force has measure $1$, unemployment is $u\in(0,1)$, vacancies are $v>0$, the discount rate is $r>0$ and matches separate at rate $s>0$. A filled job produces flow output $p>0$, an unemployed worker receives flow income $z$ with $z<p$, and an open vacancy costs $c>0$ per unit time.

**Definition (Matching economy).** A matching function $m:\mathbb{R}_{+}^{2}\to\mathbb{R}_{+}$ is continuous, increasing in each argument, homogeneous of degree one, and satisfies $m(0,v)=m(u,0)=0$. Market tightness is $\theta=v/u>0$, and the job-finding and vacancy-filling rates are

$$
f(\theta)=\frac{m(u,v)}{u}=m(1,\theta),\qquad q(\theta)=\frac{m(u,v)}{v}=\frac{m(1,\theta)}{\theta},
$$

so $f(\theta)=\theta q(\theta)$ with $f$ nondecreasing and $q$ nonincreasing. The standard boundary conventions are $q(\theta)\to\infty$ as $\theta\to0$ and $q(\theta)\to0$ as $\theta\to\infty$. Unemployment evolves by $\dot u=s(1-u)-f(\theta)u$, with steady state $u=s/(s+f(\theta))$.

**Definition (Asset values and free entry).** Given a wage $w$, the values of unemployment $U$, employment $W$, a vacancy $V$ and a filled job $J$ satisfy

$$
rU=z+f(\theta)(W-U),\quad rW=w+s(U-W),\quad rV=-c+q(\theta)(J-V),\quad rJ=p-w+s(V-J).
$$

Free entry of vacancies imposes $V=0$, hence $J=c/q(\theta)$; the division is well defined because $\theta>0$ gives $q(\theta)>0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Pissarides (2000), Equilibrium Unemployment Theory, 2nd ed., MIT Press.
- [Mortensen and Pissarides (1994), Job Creation and Job Destruction in the Theory of Unemployment, Review of Economic Studies 61, 397-415](https://doi.org/10.2307/2297896)
- [Burdett and Mortensen (1998), Wage Differentials, Employer Size, and Unemployment, International Economic Review 39, 257](https://doi.org/10.2307/2527292)
