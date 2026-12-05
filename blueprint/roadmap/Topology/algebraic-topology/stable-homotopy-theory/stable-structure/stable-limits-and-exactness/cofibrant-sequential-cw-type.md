# The CW type of a cofibrant sequential spectrum

A cofibrant sequential N-spectrum has levels of CW homotopy type and bonding maps that
are h-cofibrations. Any prespectrum satisfying these two conditions has the homotopy
type of a classical CW prespectrum.

## Proof sketch

Inspect the free generating cell attachments and their retracts levelwise for the first
assertion. For the second, the truncation pushouts of Lemma 11.1 have h-cofibration
transition maps, so their colimit has the homotopy type of its telescope. Inductively
replace levels by CW complexes and bonding maps by subcomplex inclusions, then compare
the two telescopes.

## Depends on

- [A classical sequential CW spectrum](sequential-cw-spectrum.md)
- [A free sequential spectrum](sequential-free-spectrum.md)

## Expansion

- Extract the truncation-pushout presentation (MMSS Lemma 11.1) and the telescope comparison used by this replacement proof.

## Sources

- Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Proc. LMS 82 (2001), 441–512 — [checked edition](https://www.math.uchicago.edu/~may/PAPERS/mmssLMSDec30.pdf), Lemma 11.4 and proof, with Lemma 11.1 truncation pushouts.
