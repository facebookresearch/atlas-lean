# Population p-value test for mixture alternatives

On the unit cube $[0,1]^d$ with $d\ge 1$, let $f_0$ and $f_1$ be the nominal and
mixing densities of the likelihood-ratio p-value $p$. The observation $\eta$ has density

$$
f_\pi=(1-\pi)f_0+\pi f_1,\qquad 0\le\pi\le 1.
$$

The null hypothesis is $\pi=0$ and the alternative is $0<\pi\le 1$. For a prescribed
false-alarm bound $0<\alpha<1$, the **population test** rejects the null exactly when
$p(\eta)\le\alpha$ and otherwise accepts it, on the domain of $p$. The false-alarm
constraint on a test is that its rejection probability under $f_0$ be at most $\alpha$.

## Depends on

- [Likelihood-ratio p-value for anomaly detection](anomaly-likelihood-ratio-p-value.md)

## Proof depends on

None.

## Sources

- M. Zhao and V. Saligrama, [*Anomaly Detection with Score functions based on Nearest Neighbor Graphs*](https://proceedings.neurips.cc/paper_files/paper/2009/file/996a7fa078cc36c46d02f9af3bef918b-Paper.pdf), Advances in Neural Information Processing Systems 22 (2009), §3, testing problem, Definition 1 and decision rule in Theorem 1, p. 4.
