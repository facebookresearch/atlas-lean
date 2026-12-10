# Wire labels with complementary pointers

For wire coins $(k,r)$ the label of $b$ is
$(k(b), b \mathbin{\mathrm{xor}} r)$. Its pointer distinguishes the two labels even when the
key payloads coincide.

## Sources

- D. Evans, V. Kolesnikov and M. Rosulek, *A Pragmatic Introduction to Secure Multi-Party Computation*, version of 11 June 2022, §3.1.2, Figure 3.1, step 1 (complementary pointer bits).
