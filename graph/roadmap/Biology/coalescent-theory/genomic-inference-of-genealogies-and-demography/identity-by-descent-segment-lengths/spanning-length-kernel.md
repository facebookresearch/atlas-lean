# Erlang-2 kernel of IBD spanning segment lengths

Given the time `t` (in generations) to the
most recent common ancestor of two haplotypes at a site, the law of the genetic length (in cM) of
the shared segment spanning the site: for `t > 0` the Erlang-2 law `gammaMeasure 2 (t / 50)`, of
shape `2` and rate `t / 50` per cM. For `t ≤ 0` the kernel is the Dirac mass at `0`, a
convention.
