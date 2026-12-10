# Replicated sharing: two parties hold every share, and one party's pair is uniform

Let $R$
be a finite abelian group and let $x \in R$. Parties and shares are indexed modulo $3$.
* For every two distinct parties $i \ne i'$ there is a map that recovers every triple of shares
  $s$ from the pairs $(s_i, s_{i+1})$ and $(s_{i'}, s_{i'+1})$.
* For every party $i$, when the triple $s$ is drawn uniformly among those with
  $s_0 + s_1 + s_2 = x$, the pair $(s_i, s_{i+1})$ is uniform on $R \times R$, so its
  distribution is the same for every $x$.

Source's version: Wagh et al. define the sharing modulo an integer $m$, the shares being "otherwise
random"; Evans, Kolesnikov and Rosulek state the hiding for 3-out-of-3 additive sharing "in an
appropriate ring, such as Z2 for Boolean circuits".

## Sources

- Wagh et al., *Falcon*, Proceedings on Privacy Enhancing Technologies 2021(1), §3.1, p. 193, for the sharing; both properties are derived here. Evans, Kolesnikov and Rosulek, *A Pragmatic Introduction to Secure Multi-Party Computation*, NOW Publishers (2018), §7.1.2, p. 129 in the authors' copy (version of June 11, 2022), state that two of the three shares of an additive sharing perfectly hide the secret from the party that holds them.
