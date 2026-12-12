# Taxonomy of disease

When do two classifications support the same count or subtype comparison? Start by counting episodes with several inherited labels, then ask which distinctions a release map erases. [Harvard DBMI](https://dbmi.hms.harvard.edu/research-areas/taxonomy-disease) identifies the research area and its interest in subtypes and etiology; it is not the syllabus or a source for the theorems.

## Courses

- [Undergraduate: count episodes, not paths](undergraduate.md). Start with sets, simple graphs and means. Finish by explaining how two counts of seven and six can describe only nine episodes.
- [Graduate: what survives a change of classification?](graduate.md). Start with that counting rule, partial orders, linear algebra and held-out validation. Finish by proving exactly when a query is recoverable and testing whether subtype assignments reproduce.

## Mathematical articles

- [Episode support of a disease concept](episode-support.md)
- [A crosswalk on atomic categories](atomic-crosswalk.md)
- [When an additive query descends to the histogram quotient](additive-query.md)

**Check a crosswalk before counting.** Each eligible episode contributes to exactly one old atom. Freeze both releases, the eligible atoms and both endpoints of every mapping pair. Reject out-of-scope endpoints. Count distinct targets per source, not rows in a mapping file. Flag zero as unmapped and more than one as ambiguous. Several sources may have the same target; a target with no sources gets a zero count. Passing these structural tests does not establish semantic equivalence or authorize a clinical coding decision. The [SKOS Reference, Recommendation of 18 August 2009, §10.6.8](https://www.w3.org/TR/2009/REC-skos-reference-20090818/#mapping) says: "owl:sameAs, owl:equivalentClass or owl:equivalentProperty would typically be inappropriate for linking SKOS concepts in different concept schemes, because the formal consequences that follow could be undesirable." The requirement of exactly one target per source belongs to this counting model, not to SKOS.

Disease taxonomy owns the meaning of concepts, proposed subtypes and changes of classification here. Predictive scoring belongs to artificial intelligence; query execution and metadata belong to biomedical discovery infrastructure. Neither a projected graph edge nor a stable code or cluster establishes a biological cause. The examples are invented reporting decisions, not clinical recommendations.
