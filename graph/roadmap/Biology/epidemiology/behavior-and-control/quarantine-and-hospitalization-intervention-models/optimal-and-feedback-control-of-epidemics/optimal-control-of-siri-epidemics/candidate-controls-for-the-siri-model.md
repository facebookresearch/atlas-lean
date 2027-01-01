# Candidate controls for the SIRI model

Let $T,\beta,\hat\beta,\gamma$ be positive real numbers, $0<p_{\min}\leq 1$ and $0<v_{\max}<1$. Write $B=[p_{\min},1]\times[0,v_{\max}]$ and let $c_P,c_I,c_V$ be real weights. The two controls $p,v$ are Lebesgue measurable on $[0,T]$ and $(p(t),v(t))\in B$ almost everywhere.

The susceptible, infected and recovered fractions $s,i,r$ are nonnegative with $s+i+r=1$ on $[0,T]$. For the cost state $x$ and the fractions, the equations are

$$
\begin{aligned}
\dot x&=c_P(s+r)(1-p)+c_I i+c_V s v,\\
\dot s&=-\beta s i p-s v,\\
\dot i&=\beta s i p+\hat\beta r i p-\gamma i,\\
\dot r&=-\hat\beta r i p+s v+\gamma i.
\end{aligned}
$$

For $z=(x,s,r)$ and $\lambda=(\lambda_C,\lambda_S,\lambda_R)$, let $H(z,p,v,\lambda)$ be the scalar product of $\lambda$ with the right-hand sides for $x,s,r$ in that order, substituting $i=1-s-r$. A candidate consists of the controls, the states above and a costate $\lambda$ satisfying

$$
\dot\lambda=-\nabla_z H(z,p,v,\lambda),\qquad \lambda(T)=(1,0,0),
$$

with $(p,v)$ minimising $H(z,\cdot,\cdot,\lambda)$ over $B$ almost everywhere. All four state components and all three costate components are absolutely continuous on $[0,T]$, and the differential equations hold almost everywhere there.

## Sources

- Urmee Maitra, Ashish R. Hota, Rohit Gupta, Alfred O. Hero, *Optimal protection and vaccination against epidemics with reinfection risk*, AIMS Mathematics 10 (2025), 10140–10162, DOI 10.3934/math.2025462; arXiv:2504.08191 (2025), Sections 2–4.
