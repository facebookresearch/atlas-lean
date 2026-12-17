# Shape of the pan- and core-genome curves

Along any ordering `σ : Fin n ≃ G` of the
genomes, which lists them as `G_(i+1) = σ i`:

* the pan curve `k ↦ pan {G_1, …, G_k}` is monotone and the core curve `k ↦ core {G_1, …, G_k}`
  is antitone, as functions of `k : ℕ`, with `{G_1, …, G_k}` empty for `k = 0` and all of the
  genomes for `k ≥ n`;
* `core {G_1, …, G_k} ≤ pan {G_1, …, G_k}` for `1 ≤ k ≤ n`;
* for `k < n`, the increment of the pan curve at step `k + 1` is the number of families present
  in `G_(k+1)` and absent from `G_1, …, G_k`:
  `pan {G_1, …, G_(k+1)} = pan {G_1, …, G_k} + #{f | R G_(k+1) f ∧ ∀ i ∈ {1, …, k}, ¬R G_i f}`.

Here `R g f` means that genome `g` contains a member of family `f`, and `pan(A)` and `core(A)`
count the families present in at least one and in every genome of `A`, as in N. M. Chaudhari,
V. K. Gupta and C. Dutta, *BPGA: an ultra-fast pan-genome analysis pipeline*, Scientific
Reports 6 (2016), 24373, Methods, “Pan-genome profile analysis”.
