# Relative frequency of a word form

Fix the included texts, a tokenization and normalization policy, and a target form $w$. Let $N$ be the total number of retained token positions and $c(w)$ the number whose normalized form is $w$. For $N>0$, the observed relative frequency is the proportion $c(w)/N$.

Compare the form label, not a substring, meaning or dictionary headword. In the case-folded surface sequence *do | cats | eat | bats*, *do* has one hit among four positions. A report per thousand tokens gives 250, not 250 distinct forms. The same computation is the [sample proportion](../../../Probability/statistical-estimation/likelihood-and-maximum-likelihood-estimators/bernoulli-mle/sample-proportion.md) of the Boolean labels “matches $w$.” If no retained token matches, the numerator is zero. If filtering leaves **no tokens at all**, report no frequency for this corpus, not a measured zero.

One number can conceal several decisions. State whether punctuation contributes positions, whether *Do* and *do* match, and whether an unsplit *don’t* contributes a *do*. If the question instead concerns how often *do* is an auxiliary, the numerator also requires a grammatical annotation. No assumptions about independent draws are needed for the count; any inference beyond it must name a [target population and sampling frame](corpus-sampling-frame.md).

## Depends on

- [Surface tokens and syntactic words](word-segmentation.md)
- [Sample proportion](../../../Probability/statistical-estimation/likelihood-and-maximum-likelihood-estimators/bernoulli-mle/sample-proportion.md)

## Proof depends on

None.

## Sources

- D. Biber, S. Conrad and R. Reppen, [*Corpus Linguistics: Investigating Language Structure and Use*, methodology box 6, “Norming frequency counts”](https://www.cambridge.org/core/books/abs/corpus-linguistics/norming-frequency-counts/682CFF81127A07C8FB531FD59FE5677D), opening two paragraphs: divide the raw count by text length and multiply by the reporting basis.
- Universal Dependencies, [CoNLL-U format, release 2.17](https://github.com/UniversalDependencies/docs/blob/f04761d9f637002a8313c8300bf86a0c72690767/format.md#L25-L30), field definitions FORM, LEMMA and UPOS: form, dictionary and grammatical queries address different annotation fields.
