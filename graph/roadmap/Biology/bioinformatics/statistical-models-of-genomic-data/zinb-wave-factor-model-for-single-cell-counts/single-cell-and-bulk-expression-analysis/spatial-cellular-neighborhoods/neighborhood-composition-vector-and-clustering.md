# Neighbourhood composition vector and cellular neighbourhoods

**Cellular neighbourhoods.** A tissue is imaged cell by cell: each cell has X/Y coordinates and one of a list of cell types, which in the source are 29 cell types, 28 of them biological cell types and one a class of imaging artifacts, such as tissue folds and autofluorescent precipitations. For each cell, its *window* consists of the 10 nearest neighbouring cells, including the centre cell, as measured by Euclidean distance between X/Y coordinates. Each window is converted to its *composition vector*: the vector of length 29 containing the frequency of each of the 29 cell types among the 10 cells of the window. The windows are clustered by these vectors using scikit-learn's implementation of MiniBatchKMeans, the mini-batch variant of $k$-means clustering, with $k = 10$ clusters, and each cell is allocated to the cluster of its own window. These clusters are the tissue's *cellular neighbourhoods* (CNs); the cellular neighbourhood that contains the imaging artifacts is then removed.

## Depends on

- [The k-means cost](../../../../../../ComputerScience/machine-learning/unsupervised-learning/k-means-clustering/cost.md)
- [Centroid](../../../../../../ComputerScience/machine-learning/unsupervised-learning/k-means-clustering/centroid.md)

## Remarks

**The source's version.** Schürch et al. describe the procedure as follows (STAR Methods, "Neighborhood identification"). For each cell, 258,385 in all in these tissues, every spot and patient group, they took a window made of its 10 nearest cells in Euclidean distance on the X/Y coordinates, the cell itself included. They clustered these windows according to their make-up in the 29 cell types found earlier through X-shift clustering combined with supervised merging and annotation (Data S6); 28 of these clusters were biological cell types, while one, kept to flag low-quality parts of the image, captured imaging artifacts like autofluorescent precipitates or folds in the tissue. Each window became a vector with 29 entries giving how often each cell type occurs among those 10 neighbours; the windows themselves were clustered with MiniBatchKMeans from Python's *scikit-learn*, with *k* = 10, and each cell was then given the CN of its window. The assignments were checked by overlaying them on the original H&E-stained and fluorescent tissue images, and in this step the artifact CN cluster, cellular cluster 29, was left out.

Their Results describe the same procedure for the 28 biological cell types: for each cell of the tissue they identified the 10 cells spatially nearest to it, called its window (Figure 4A.1), determined each window's CT composition over the 28 CTs (Figure 4A.2) and clustered the windows (Figure 4A.3) (Results, "Characteristic CNs of the CRC iTME Are Conserved across Patient Groups"). The Methods count 29 cell types, the 29th being the class of imaging artifacts; they report nine distinct CNs from the 28 original CTs (Figure 4B).

They motivate the construction: looking at patient samples through the spatial structures that cells form, and not only as sets of individual cells, should shed light on the processes that organize the iTME; and the most basic step beyond regarding the entire sample of a patient as one uniform mix of individual cells, that is, beyond its CT composition, was to describe the tissue by its CNs (same Results section).

## Sources

- C. M. Schürch, S. S. Bhate, G. L. Barlow, et al., "Coordinated Cellular Neighborhoods Orchestrate Antitumoral Immunity at the Colorectal Cancer Invasive Front", *Cell* 182 (2020) 1341–1359, STAR Methods, "Neighborhood identification", and Results, "Characteristic CNs of the CRC iTME Are Conserved across Patient Groups" (Figure 4). DOI <https://doi.org/10.1016/j.cell.2020.07.005>. PMCID PMC7479520.
