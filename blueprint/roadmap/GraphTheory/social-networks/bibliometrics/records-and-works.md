# Which work does a record describe?

A catalog record describes a resource; it need not stand for one distinct work. Before counting citations, decide what a target is and record why two identifiers do or do not belong to the same target.

## Catalog the example

Suppose a print report and its digital reproduction contain the same text. In the IFLA Library Reference Model, the **work** is the intellectual or artistic content of a distinct creation, the **expression** is the particular combination of signs that conveys it, the **manifestation** groups carriers assumed to share content and aspects of physical form under a common production plan, and an **item** is an object (or objects) carrying signs that convey that content. In this example the two manifestations embody the same expression of the same work. A particular library's print copy is an item. A revised or aggregated publication needs a fresh cataloging decision; the example is not a rule that every edition or every record describes exactly one work.

| Local record | Catalog evidence | Resolved work key |
| --- | --- | --- |
| `print-17` | Title *Tidal Tables*, creator Rowan, print issue | A |
| `scan-42` | Same text; reproduction statement names `print-17` | A |
| `report-8` | Title *Tidal Tables*, different creator and content | B |

These are invented records. If a reference names the scan and another names the print issue, both resolve to A for a work-level report. Identical titles alone do not justify merging A and B. Keep the original identifier, the chosen work key, the evidence for the match and any unresolved alternatives. Do not silently convert an unresolved reference to a known absence of citations.

## Organization is a separate choice

A controlled subject term answers “what is this about?”; a work key answers “which work is this?” Give both A and B the term *tides*. A subject search should now return both, not merge them. A creator field helps distinguish records but is not the unit of this analysis. For the next exercise, publish a frozen crosswalk for the unambiguous records and retain a separate list for unresolved ones.

## Sources

- IFLA, [*Library Reference Model* (August 2017)](https://www.ifla.org/wp-content/uploads/2019/05/assets/cataloguing/frbr-lrm/ifla-lrm-august-2017.pdf), §4.1.3, Table 4.2, entries LRM-E2 through LRM-E5 (work, expression, manifestation, item); §4.3.3, relationship LRM-R12 (work has as subject res). The table of identifiers above is a teaching example, not an IFLA matching algorithm.
