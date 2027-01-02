# Dual microRNA modulation in an orthotopic triple-negative breast cancer mouse model

An RNA-triple-helix hydrogel carrying a microRNA mimic and an antagomiR was evaluated in female immunodeficient mice bearing orthotopic tumors of a human triple-negative breast-cancer line. The study reports tumor measurements thirteen days after implantation and humane-endpoint survival comparisons across arms.

The result with its exact envelope:

- *Model.* Female SCID hairless congenic mice with orthotopic MDA-MB-231 human breast-cancer xenografts; n = 5 per group. This is a preclinical implant study, not a clinical efficacy study.
- *Tumor measurement.* Figure 5 reports tumor burden after treatment, including the thirteen-day observation, with hydrogel-alone and scrambled-triplex controls and other therapeutic arms. The percentage reference is not defined clearly enough in the cited paragraph to interpret it as shrinkage from pretreatment volume, so the percentages are not reproduced. The separate single-cargo comparisons referenced through supplements are not treated as one matched comparison.
- *Survival.* Kaplan-Meier curves for the triplex, scrambled-triplex and drug-loaded arms were compared with a log-rank (Mantel-Cox) test reported at the figure level as P = 0.006 (n = 5), with humane-endpoint cutoffs stated. The figure does not report a pairwise test, so the value is not assigned here to any single two-arm contrast.
- *Supporting observations.* Reduced Ki67 staining and reduced vascularization on stained sections relative to the scrambled-triplex group; gene-expression changes measured by quantitative PCR on resected tumors are correlates, not demonstrations of direct target engagement.

Mouse data with human tumor cells in an immunodeficient host: no human-efficacy inference, and no extension to other tumor types or routes.

## Context

Research level, read as a property of a specific device in a specific model. The informative comparison is scrambled versus active triplex in the same hydrogel, which separates sequence-dependent action from the material's presence.

## Depends on

- [RNA triple-helix construct for co-delivery of two microRNA cargos](./rna-triple-helix-delivery-construct.md)
- [MicroRNA silencing and the mimic/antagomiR pair](./microrna-silencing-pathway.md)
- [Species, model system and the scope of a preclinical claim](../preclinical-model-systems/species-and-model-system-scope.md)
- [Kaplan-Meier survival estimate](../../../../Probability/nonparametric-survival/censored-data-and-the-kaplan-meier-estimator/kaplan-meier-estimator/km-survival.md)
- [Caliper-based tumor-volume estimate in the orthotopic breast cancer study](./caliper-based-tumor-volume-estimate.md)

## Proof depends on

None.

## Expansion


Toward a mathematical statement one would need: a tumor-growth model with identifiable parameters instead of a single endpoint ratio; an uncertainty decomposition across animals, measurement and model choice; a stated inferential target, such as a difference in growth rate rather than per-cent reduction on a fixed day; and pairwise comparisons with multiplicity control if arm-to-arm survival claims are wanted. The transcriptional correlates would require separate target-validation experiments.

The [caliper-based tumor-volume estimate](./caliper-based-tumor-volume-estimate.md) defines the volume for an individual measurement but does not specify the reference for the reported percentage reduction.

## Sources

- J. Conde, N. Oliva, M. Atilano, H. S. Song, N. Artzi, "Self-assembled RNA-triple-helix hydrogel scaffold for microRNA modulation in the tumour microenvironment", *Nature Materials* 15(3):353-363 (2016). DOI 10.1038/nmat4497. Read: PubMed Central author manuscript PMC6594154 - Figure 5c caption (female SCID hairless congenic mice, xenograft, n = 5 per group), Figure 5f and the in vivo section (almost 90% reduction at 13 days with n = 5 and P < 0.001; 50% for single microRNAs; 25% and 35% for the two chemotherapeutics; no reduction for hydrogel alone, control triplex and bevacizumab), Figure 5g caption (Kaplan-Meier curves, log-rank Mantel-Cox, P = 0.006, humane cutoff criteria, implantation on day 22), Figure 5e (Ki67), Figure 5d (vascularisation) and Figure 5h (expression heat map). https://pmc.ncbi.nlm.nih.gov/articles/PMC6594154/
