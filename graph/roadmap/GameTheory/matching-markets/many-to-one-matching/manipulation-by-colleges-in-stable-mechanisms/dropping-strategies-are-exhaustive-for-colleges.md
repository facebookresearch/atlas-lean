# Dropping strategies are exhaustive for colleges

Let $\varphi$ be a stable mechanism for [college-admissions markets](college-admissions-with-responsive-preferences-and-dropping-strategies.md), $(P, q)$ the true lists and quotas, and $\mu = \varphi((\tilde P_c, P_{-c}), (\tilde q_c, q_{-c}))$ the outcome of some report of college $c$. Let $P'_c$ list the students of $A = \{s \in \mu(c) : s \mathrel{P_c} \varnothing\}$ in their order under $P_c$ and declare every other student unacceptable. Then $(P'_c, q_c)$ is a dropping strategy and

$$\varphi((P'_c, P_{-c}), q)(c) \succeq_c \mu(c).$$

So if $c$ gains from reporting $(\tilde P_c, \tilde q_c)$, it gains from the dropping strategy $(P'_c, q_c)$.

## Sources

- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, Lemma 1 (Section I.C) and its proof in Appendix B.1.1; locators follow the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608> The source's proof does not cover an outcome $\mu(c)$ with more students than the true quota $q_c$; that case is derived here, by responsiveness.
